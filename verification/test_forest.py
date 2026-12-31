#!/usr/bin/env python3
"""Exhaust small incidence families. No actual sigma collision is assumed."""

import json
from collections import Counter
from itertools import combinations
from math import comb

from plain import need

import forest_check as f


def groups(n):
    return [tuple(z) for i in range(2, n + 1) for z in combinations(range(n), i)]


def connected(n, sets):
    # Traverse the bipartite graph itself. Acyclic iff |edges| + c = |vertices|.
    nbr = [set() for _ in range(n + len(sets))]
    edges = 0
    for j, t in enumerate(sets, n):
        for x in t:
            nbr[j].add(x)
            nbr[x].add(j)
            edges += 1
    comp = [-1] * len(nbr)
    r = 0
    for x in range(len(nbr)):
        if comp[x] >= 0:
            continue
        todo = [x]
        comp[x] = r
        while todo:
            j = todo.pop()
            for k in nbr[j]:
                if comp[k] < 0:
                    comp[k] = r
                    todo.append(k)
        r += 1
    return edges + r == len(nbr), comp[:n]


def accepted(n, sets):
    return [
        z
        for z in range(1 << n)
        if all(abs(2 * sum(z >> i & 1 for i in g) - len(g)) <= 1 for g in sets)
    ]


def examine(n, sets):
    good, comp = connected(n, sets)
    tree = [-1] * n
    try:
        for rows in sets:
            f.insert(tree, rows)
    except ValueError:
        need(not good, "rejected a forest")
        return None
    need(good, "accepted a cycle")
    for i, j in combinations(range(n), 2):
        need((comp[i] == comp[j]) == (f.root(tree, i) == f.root(tree, j)), "components")
    hist = Counter(map(len, sets))
    xs = accepted(n, sets)
    k, c = f.choices(n, hist)
    need(len(xs) == k and c == len(set(comp)), "configuration count")

    # Directly count the support of selected output coordinates.
    def image(z):
        return tuple(sum(z >> i & 1 for i in g) for g in sets)

    need(len(set(map(image, xs))) <= 2 ** sum(d % 2 for d in map(len, sets)), "output count")
    tests = 0
    for mask in range(1 << n):
        d = mask.bit_count()
        if len({comp[i] for i in range(n) if mask >> i & 1}) != d:
            continue
        got = Counter((z & mask).bit_count() for z in xs)
        for t in range(d + 1):
            need((got[t] << d) == k * comb(d, t), "binomial marginal")
        tests += 1
    return k, tests


def full():
    seen = Counter()
    for n in range(1, 6):
        allsets = groups(n)
        for k in range(n):
            for sets in combinations(allsets, k):
                r = examine(n, sets)
                if r is None:
                    seen["cyclic"] += 1
                else:
                    seen["forests"] += 1
                    seen["accepted"] += r[0]
                    seen["marginals"] += r[1]
    for n, sets in [
        (9, [(0, 1, 2), (1, 3, 4), (3, 5), (2, 6, 7, 8)]),
        (10, [(0, 1, 2, 3), (0, 4), (5, 6, 7), (5, 8, 9)]),
        (12, [(0, 1, 2, 3), (0, 4, 5), (2, 6, 7), (7, 8), (8, 9, 10, 11)]),
    ]:
        k, t = examine(n, sets)
        seen["large_forests"] += 1
        seen["large_accepted"] += k
        seen["large_marginals"] += t
    need(not accepted(3, [(0, 1), (1, 2), (0, 2)]), "triangle")
    z = accepted(3, [(0, 1), (1, 2)])
    need(sorted((x & 5).bit_count() for x in z) == [0, 2], "correlated endpoints")
    # A repetition inside the same input row must be excluded as well.
    end = 1 << 31
    tree = [-2, 0, -1, -1]
    bad = f.mark_shared(73, 4, tree, [17, 41 | end, 41 | end, 17, 73, 73 | end, 17 | end])
    need(bad[17 // 8] == 0 and bad[41 // 8] == 1 and bad[73 // 8] == 1, "shared marker")
    return seen


if __name__ == "__main__":
    print(json.dumps(full(), indent=2))
