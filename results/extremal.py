#!/usr/bin/env python3
"""Enumerate sigma_k(n) > phi(n)^(k+1) up to the proven bounds of Section 9.1."""
from math import gcd

# k, inclusive search bound, expected count, maximum
CASES = [(1, 60, 7, 30), (2, 110, 15, 60), (3, 500, 38, 420), (4, 2310, 111, 2310)]


def solutions(k, bound):
    sums = [0] * (bound + 1)
    for d in range(1, bound + 1):
        for n in range(d, bound + 1, d):
            sums[n] += d**k
    for n in range(1, bound + 1):
        phi = sum(gcd(m, n) == 1 for m in range(1, n + 1))
        if sums[n] > phi**(k + 1):
            yield n


if __name__ == "__main__":
    for k, bound, count, largest in CASES:
        terms = list(solutions(k, bound))
        if (len(terms), terms[-1]) != (count, largest):
            raise ArithmeticError(f"Unexpected results for k={k}")
        print(f"A{64373 + k:06d} count={len(terms)} max={terms[-1]}")
        print(*terms, sep=",")
