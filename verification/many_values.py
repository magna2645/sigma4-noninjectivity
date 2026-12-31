#!/usr/bin/env python3
"""Extra counts for the theorem on distinct values of sigma_4.

Run after 'bash verify.sh full'. The main check supplies the forest property,
complete supports and the mean logarithmic multiplicity bound. Here we check
primality of *all* factor labels, the branching ratios and the extra rows
determined by the output. Standard library only.
"""
from collections import Counter
from hashlib import sha256
from math import comb, prod
from pathlib import Path

import plain
from read_rows import END, audit

ROOT = Path(__file__).resolve().parents[1]
DATA = ROOT / "work" / "forest"
LIMIT = 200_000_000


def check(test, reason):
    if not test:
        raise ValueError(reason)


def fixed_data():
    for name in ("SHA256SUMS", "ROWS.sha256"):
        for line in (ROOT / "data" / name).read_text(encoding="ascii").splitlines():
            digest, filename = line.split()
            with (DATA / filename).open("rb") as src:
                h = sha256()
                for block in iter(lambda: src.read(1024 * 1024), b""):
                    h.update(block)
            check(h.hexdigest() == digest, filename)


def main():
    fixed_data()
    primes = plain.read(DATA / "bases.p64", "Q")
    exponents = plain.read(DATA / "exponents.e32", "I")
    rows = plain.read(DATA / "factors.rows", "I")
    r = len(primes)
    check(r == 3_515_085, "row count")
    # Every odd factor is checked against the sieve, including unselected ones.
    audit(LIMIT, primes, exponents, rows)
    # Basic divisor count on the same table, for comparison in Section 1.
    terms = [v + 1 for v in exponents if v]
    while len(terms) > 1:
        terms = [prod(terms[i:i+32]) for i in range(0, len(terms), 32)]
    check(((r + 1) * terms[0]).bit_length() == 4_786_790, "divisor count")
    touched = bytearray(r)
    degrees = Counter()
    with (DATA / "selection.groups").open("rb") as groups:
        for line in groups:
            q, *support = map(int, line.split())
            check(q >= 3 and len(support) >= 2, "selected label")
            degrees[len(support)] += 1
            for i in support:
                check(0 <= i < r, "row index")
                touched[i] = 1
    check(sum(degrees.values()) == 1_004_374, "number of selected labels")
    edges = sum(d * v for d, v in degrees.items())
    check(edges == 3_203_024, "number of edges")
    choices = (1 << (r - edges)) * prod(
        ((1 + d % 2) * comb(d, d // 2)) ** v for d, v in degrees.items())
    check(choices.bit_length() == 2_575_434, "number of admissible subsets")

    # Odd factors have the form 8j+1. Only isolated rows update 'seen'.
    seen = bytearray(LIMIT // 8 + 1)
    i = pivots = 0
    fresh = False
    for word in rows:
        if not touched[i]:
            j = (word & (END - 1)) // 8
            if not seen[j]:
                seen[j] = 1
                fresh = True
        if word & END:
            pivots += int(fresh)
            fresh = False
            i += 1
    check(i == r and touched.count(0) == 1_114_875 and pivots == 474_561,
          "isolated rows and first appearances")
    odd = {d: v for d, v in degrees.items() if d % 2}
    check(odd == {3: 320750, 5: 44582, 7: 5190, 9: 894, 11: 184},
          "odd degrees")
    num = prod(((d + 1) // 2) ** v for d, v in odd.items())
    den = prod(d ** v for d, v in odd.items())
    check((num << 225_591) < den, "odd degree bound")
    loss = pivots + 225_591
    cap = choices.bit_length() - loss
    threshold = 93_098
    check(loss == 700_152 and cap == 1_875_282, "fiber cap")
    check(23_833_107 == 256 * threshold + 19, "main estimate")
    check(19 * 2**25 > 256 * (cap - threshold), "tail probability")
    check(loss - 25 == 700_127, "count of distinct values")
    print("degrees", sorted(degrees.items()))
    print("choice bits", choices.bit_length(), "isolated", touched.count(0),
          "first appearances", pivots)
    print("Given the main estimate: more than 2^700127 distinct values,",
          "each with more than 2^93098 preimages among divisors of N.")


if __name__ == "__main__":
    main()
