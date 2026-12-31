#!/usr/bin/env python3
"""Exact exponent criteria for two Labos counterexamples.

Python 3.11+, no imports beyond the standard library. See examples-en.md.
The numbers are n = 4 * b**e * prod(ps), with b, e, ps listed below.
"""

from math import gcd, isqrt, prod

DATA = {
    4: (
        17,
        31,
        [
            3,
            43,
            563,
            1283,
            1619,
            1907,
            34019,
            371843,
            1368083,
            1893779,
            2018483,
            4745603,
            8868323,
            9094403,
            16430339,
            25064147,
            36030227,
            181016723,
            229613459,
            352858547,
            448394483,
            706549667,
            746178899,
            965559923,
            3411024083,
            5252298803,
            6104858003,
            12061376147,
            12098344547,
            14125515347,
            18035563523,
            21014573123,
            24319442627,
            38317311203,
            61463641619,
            66157980947,
            140381445539,
            212476424099,
            237402969443,
            329181971939,
            392897354099,
            488613071747,
            873032464883,
            1012124874323,
            1084792075427,
            1099493779667,
            2508252460067,
            3069998826227,
            3409191418307,
            4445828069843,
            6322051499747,
            6567681902099,
            7188731796899,
            8219936043443,
            15422012473619,
            20055369979187,
            20181385672307,
            24838234576643,
            44426801376899,
            47883151781747,
            74537897843699,
            84444644819027,
            95403048074339,
            96508603661363,
        ],
    ),
    12: (
        137,
        15,
        [
            223,
            227,
            563,
            1907,
            6563,
            160163,
            1777859,
            34376723,
            43956323,
            96235523,
            965559923,
            2228546627,
            13964122259,
            22056071267,
            34102838387,
            75118308467,
            120098456243,
            1525436176163,
            1954366777283,
            3368652463523,
            11500469555123,
            14196008800979,
        ],
    ),
}


def need(b, label):
    if not b:
        raise ValueError(label)


def prime(x):
    if x < 2 or x % 2 == 0:
        return x == 2
    for u in range(3, isqrt(x) + 1, 2):
        if x % u == 0:
            return False
    return True


def check(k):
    b, e, P = DATA[k]
    ell, z = (7, 3457) if k == 4 else (37, 769)
    params = [(2, 2), (b, e)] + [(p, 1) for p in P]
    need(len(set(p for p, a in params)) == len(params), "distinct")
    need(all(prime(p) for p, a in params), "prime bases")
    n = prod(p**a for p, a in params)
    phi = prod((p - 1) * p ** (a - 1) for p, a in params)

    def sigma(j):
        return prod(sum(p ** (j * i) for i in range(a + 1)) for p, a in params)

    def localzero(j, q):
        return any(sum(pow(p, i * j, q) for i in range(a + 1)) % q == 0 for p, a in params)

    for q in [ell, z, 41]:
        need(prime(q) and phi % q == 0, "required divisor")
    # For j>=1 the zero predicate for sigma_j modulo prime q depends only on j mod (q-1).
    # This includes the case p=q, when the local sum is always 1.
    for j in range(1, z):
        if j % 4:
            need(not localzero(j, z), "4 | j")
    for j in range(8, 41, 8):
        need(not localzero(j, 41), "8 does not divide j")
    for j in range(4, ell * 4, 4):
        # Use lcm(4,ell-1) or more. At a multiple j=4w, ell must divide sigma_j.
        w = j // 4
        need(
            localzero(j, ell) == (w % 3 != 0 if k == 4 else w % 3 == 0 and w % 9 != 0),
            "3-adic restriction",
        )
    need(sigma(k) % phi == 0, "initial success")
    need(phi // gcd(sigma(3 * k), phi) == ell, "exact loss")
    # Independent finite check on the first 24 exponents.
    for j in range(1, 25):
        need((sigma(j) % phi == 0) == (j % k == 0 and gcd(j // k, 6) == 1), "overlap")
    print("k", k, "primes", len(P) + 2, "digits", len(str(n)), "largest", max(P))
    print("n", n)
    print("required", z, 41, ell, "loss at", 3 * k, ell, "PASS", flush=True)
    return n, phi


if __name__ == "__main__":
    for k in DATA:
        check(k)
