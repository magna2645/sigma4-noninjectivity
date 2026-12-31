#!/usr/bin/env python3
"""Weighted criterion. Requires only plain.py.

Every exponent with a binomial weight is checked by lifting the four
roots separately. No cross-coordinate independence is assumed.
"""

import argparse
import json
import time
from bisect import bisect_left
from collections import Counter
from math import comb

import plain


def lift(q):
    roots = set()
    for v in range(2, q):
        a = pow(v, (q - 1) // 8, q)
        if pow(a, 4, q) == q - 1:
            roots = {a, q - a, pow(a, 3, q), q - pow(a, 3, q)}
            break
    plain.need(len(roots) == 4, "roots modulo q")
    for z in roots:
        plain.need((z**4 + 1) % q == 0, "not a root")
        c = -(z**4 + 1) // q * pow(4 * z**3, -1, q) % q
        y = z + c * q
        plain.need(0 < y < q * q and (y**4 + 1) % (q * q) == 0, "root modulo q^2")
        yield y


def repeated(p, q):
    Q = q * q
    for start in lift(q):
        t = start
        while t <= p[-1]:
            i = bisect_left(p, t)
            if i < len(p) and p[i] == t:
                return True
            t += Q
    return False


def uni(d, s):
    return (pow(d + 1, s) - 1).bit_length()


def cost(d, s):
    # Group symmetric j, d-j.
    x = 0
    for j in range(d // 2 + 1):
        b = comb(d, j)
        w = 1 if 2 * j == d else 2
        x += w * b * (pow(b, s).bit_length() - 1)
    return min(uni(d, s), d * s - x // (1 << d))


def count(p, q, e, s=256, limit=192, cut=1_000_000):
    plain.need(1 <= s <= 4096 and 2 <= limit <= 1024 and cut >= 17, "parameters")
    uniform = Counter([len(p)])
    binom = Counter()
    squares = 0
    for d, r in zip(e, q, strict=True):
        if not d:
            continue
        if 2 <= d <= limit and r >= cut:
            if not repeated(p, r):
                binom[d] += 1
                continue
            squares += 1
        uniform[d] += 1
    fees = sum(n * uni(d, s) for d, n in uniform.items())
    fees += sum(n * cost(d, s) for d, n in binom.items())
    t = s * len(p) - fees
    return dict(
        scale=s,
        limit=limit,
        cut=cut,
        binomial=binom.total(),
        repeated=squares,
        total=fees,
        T=t,
        weighted_collision_proved=t > 0,
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("B", type=int)
    cli.add_argument("p64")
    cli.add_argument("e32")
    cli.add_argument("--control", action="store_true")
    args = cli.parse_args()
    p = plain.read(args.p64, "Q")
    e = plain.read(args.e32, "I")
    direct = plain.check(args.B, p, e)
    result = count(p, plain.alphabet(args.B), e)
    print(
        json.dumps(
            dict(arithmetic=direct, weighted=result, cpu_seconds=round(time.process_time(), 3)),
            indent=2,
        )
    )
    if not args.control and not result["weighted_collision_proved"]:
        raise SystemExit("inconclusive")
