#!/usr/bin/env python3
"""Elementary check with CPython 3.11+ only.

Run: python3 -B -S plain.py B sorted.p64 exponents.e32
Uses the first twelve prime bases with the bound of Sorenson and Webster,
arXiv:1509.00864, Theorem 1.1. For trial division use bash verify.sh trial.
All integers in the two large products are multiplied exactly by libmpdec.
"""

import argparse
import decimal
import json
import sys
import time
from array import array
from decimal import Decimal
from math import isqrt, prod
from pathlib import Path


def need(b, desc):
    if not b:
        raise ValueError(desc)


def prime(n):
    # Odd candidates only. n-1=2^s*t, t odd.
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    if n <= 37:
        return n in bases
    if not (n % 2 and n < 318665857834031151167461):
        return False
    t = n - 1
    s = 0
    while t % 2 == 0:
        s += 1
        t //= 2
    for a in bases:
        y = pow(a, t, n)
        if y == 1:
            continue
        for _ in range(s):
            if y == n - 1:
                break
            y = y * y % n
        else:
            return False
    return True


def alphabet(B):
    # Cross out the multiples of every odd d>=3 through sqrt(B)
    # on a list of 1 (mod 8) numbers. Keep d itself if present.
    n = (B - 1) // 8 + 1
    good = bytearray(b"\x01") * n
    good[0] = 0
    for d in range(3, isqrt(B) + 1, 2):
        j = (-pow(8, -1, d)) % d
        if 8 * j + 1 == d:
            j += d
        if j < n:
            good[j::d] = bytes(1 + (n - 1 - j) // d)
    return array("I", (8 * i + 1 for i, v in enumerate(good) if v))


def balanced(n, get):
    def mul(l, h):
        if h - l <= 32:
            return prod(get(i) for i in range(l, h))
        m = (l + h) // 2
        return mul(l, m) * mul(m, h)

    return mul(0, n)


def read(path, c):
    x = array(c, Path(path).read_bytes())
    need(x.itemsize == ({"I": 4, "Q": 8}[c]), "word size")
    if sys.byteorder != "little":
        x.byteswap()
    return x


def note(tag):
    print(tag, round(time.process_time(), 3), "CPU seconds", file=sys.stderr, flush=True)


def check(B, p, e):
    r = len(p)
    need(0 < r <= 50_000_000 and 17 <= B <= 1_100_000_000, "dimensions")
    h = 1
    for a in p:
        need(h < a <= 2**50 and a % 2 and prime(a), "odd primes in strictly increasing order")
        h = a
    note("Primes")
    q = alphabet(B)
    need(len(e) == len(q) and sum(e) <= 200 * r, "exponent table")
    note("Alphabet")
    # At most 200 binary digits per input term and hence fewer than 64r+1
    # decimal digits in the correct product. Trap every rounding signal.
    with decimal.localcontext() as c:
        c.prec = 64 * r + 1
        c.Emax = 64 * r + 1
        for signal in c.traps:
            c.traps[signal] = True
        c.clear_flags()
        left = balanced(r, lambda i: Decimal((p[i] ** 4 + 1) // 2))
        need(isinstance(left, Decimal) and left.is_finite() and left > 0, "left product")
        ndig = left.adjusted() + 1
        note("Left product")
        right = balanced(len(q), lambda j: Decimal(q[j]) ** e[j] if e[j] else Decimal(1))
        need(not any(c.flags.values()) and left == right, "exact product identity")
        note("Right product")
        del left, right
    # Use ordinary Python integers for the decisive comparison.
    D = (r + 1) * balanced(len(e), lambda j: e[j] + 1)
    bits = D.bit_length()
    return dict(
        B=B,
        r=r,
        p_min=p[0],
        p_max=h,
        odd_labels=len(e),
        nonzero=sum(a > 0 for a in e),
        decimal_digits_odd=ndig,
        divisor_bits=bits,
        gap=r - bits,
        collision_proved=bits <= r,
        cpu_seconds=round(time.process_time(), 3),
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("B", type=int)
    cli.add_argument("p64")
    cli.add_argument("e32")
    cli.add_argument(
        "--control", action="store_true", help="accept an inconclusive arithmetic test"
    )
    opt = cli.parse_args()
    result = check(opt.B, read(opt.p64, "Q"), read(opt.e32, "I"))
    print(json.dumps(result, indent=2))
    if not opt.control and not result["collision_proved"]:
        raise SystemExit("inconclusive")
