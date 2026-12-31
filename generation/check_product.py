#!/usr/bin/env python3
"""Verify the elementary sigma_4 certificate, from scratch.

Needs Python 3.11+ and python-flint (tested with 0.9.0). No search programs.
Use --control to accept a correctly factored example where counting fails.
"""

import argparse
import json
import sys
import time
from array import array
from math import isqrt
from pathlib import Path

from flint import fmpz


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read(name, code, width):
    items = array(code)
    require(items.itemsize == width, "word size")
    items.frombytes(Path(name).read_bytes())
    if sys.byteorder != "little":
        items.byteswap()
    return items


def factors(bound):
    # Eratosthenes; q=2 is handled separately.
    sieve = bytearray(b"\x01") * (bound + 1)
    for d in range(2, isqrt(bound) + 1):
        if sieve[d]:
            sieve[d * d :: d] = bytes(1 + (bound - d * d) // d)
    return array("I", (q for q in range(17, bound + 1, 8) if sieve[q]))


def product(n, f):
    def part(a, b):
        if b - a > 64:
            m = (a + b) // 2
            return part(a, m) * part(m, b)
        t = fmpz(1)
        for i in range(a, b):
            t *= f(i)
        return t

    return part(0, n)


def verify(B, base, exponent, control=False):
    p = read(base, "Q", 8)
    e = read(exponent, "I", 4)
    details, _ = arithmetic(B, p, e)
    if not control:
        require(details["collision_proved"], "divisor-count test inconclusive")
    return details


def arithmetic(B, p, e):
    r = len(p)
    require(r and 17 <= B < 2**32, "dimensions")
    previous = 1
    for v in p:
        require(previous < v and v % 2 and fmpz(v).is_prime(), "need increasing odd primes")
        previous = v
    q = factors(B)
    require(len(q) == len(e), "length of exponent table")
    require(sum(e) <= 256 * r, "impossible exponent")
    # All products, including the factor 2^r, are exact.
    left = product(r, lambda i: p[i] ** 4 + 1)
    right = product(len(q), lambda j: fmpz(q[j]) ** e[j]) << r
    require(left == right, "product mismatch")
    divisors = (r + 1) * product(len(e), lambda i: e[i] + 1)
    b = divisors.bit_length()
    details = dict(
        B=B,
        r=r,
        min_p=p[0],
        max_p=p[-1],
        odd_labels=len(q),
        odd_used=sum(a > 0 for a in e),
        product_bits=left.bit_length(),
        divisor_bits=b,
        surplus=r - b,
        collision_proved=b <= r,
    )
    return details, q


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("B", type=int)
    cli.add_argument("p64")
    cli.add_argument("e32")
    cli.add_argument("--control", action="store_true")
    a = cli.parse_args()
    t = time.process_time()
    result = verify(a.B, a.p64, a.e32, a.control)
    print(json.dumps(dict(**result, cpu_seconds=round(time.process_time() - t, 4)), indent=2))
