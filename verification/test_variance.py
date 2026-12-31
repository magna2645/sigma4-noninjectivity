#!/usr/bin/env python3
"""Exhaust the variance bound on small correlated coordinate sums."""

import json
from array import array
from collections import Counter
from itertools import combinations, product
from math import prod

from plain import need

import forest_check as f
import variance as v
from read_rows import END
from test_forest import accepted, connected, groups


def prices():
    n = 0
    for s in [1, 2, 3, 7, 16, 255, 256, 512, 1023, 2048]:
        for Q in [*range(1, 41), 257, 2**53 + 1, 50_000_000**2]:
            c = v.gaussian(Q, s)
            d = pow(40, s)
            x = pow(57 * (3 * Q + 1), s)
            need((d << (2 * c - 2)) < x <= (d << (2 * c)), "ceil with integer powers")
            n += 1
    return n


def sample(n, sets):
    good, comp = connected(n, sets)
    if not good:
        return Counter(cyclic=1)
    tree = array("i", [-1]) * n
    for t in sets:
        f.insert(tree, t)
    xs = accepted(n, sets)
    seen = Counter(forests=1)
    # Coordinate 17 is included once in each row and ignored. Coordinate 41
    # may have two occurrences in a row. Coordinate 73 occurs in every row.
    k = len(xs)
    for w in product(range(3), repeat=n):
        d = sum(w)
        if not d:
            continue
        q = [17, 41, 73]
        items = array("I")
        for m in w:
            items.extend([17] + [41] * m + [73 | END])
        z = v.repeats(73, tree, items, q, [1, 0, 0])
        ref = sum(w[i] * w[j] for i, j in product(range(n), repeat=2) if comp[i] == comp[j])
        need(
            z[41] == ref - d and z[17] == 0 and z[73] + n == sum(x * x for x in tree if x < 0),
            "pairs",
        )
        freq = Counter(sum((x >> i & 1) * a for i, a in enumerate(w)) for x in xs)
        need(sum((2 * j - d) ** 2 * y for j, y in freq.items()) <= ref * k, "second moment")
        # Entropy <= price / s by exponentiating, using all choices.
        s = 11
        c = v.gaussian(ref, s)
        need(k ** (k * s) <= prod(y ** (y * s) for y in freq.values()) << (k * c), "entropy")
        seen["marginals"] += 1
        if ref > d:
            seen["recurrent"] += 1
    return seen


def test():
    seen = Counter(ceilings=prices())
    for n in range(1, 5):
        for r in range(n):
            for sets in combinations(groups(n), r):
                seen.update(sample(n, sets))
    for fam in [[(0, 1), (1, 2), (2, 3), (3, 4)], [(0, 1, 2), (0, 3, 4)], [(0, 1, 2), (2, 3)]]:
        seen.update(sample(5, fam))
    # Two correlated bits, neither in separate components nor in separate rows.
    need(
        v.repeats(41, [-2, 0, -1], [17, 41, 41 | END, 41 | END, 17 | END], [17, 41], [0, 0])
        == {41: 6},
        "multiple occurrences",
    )
    return seen


if __name__ == "__main__":
    print(json.dumps(test(), indent=2))
