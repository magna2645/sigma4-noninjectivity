#!/usr/bin/env python3
"""Verify a forest of overlapping supports.

Without --rows, use the exact number of choices and the elementary bound.
With --rows, verify every row and apply a second weighted criterion.
"""

import argparse
import json
import time
from array import array
from bisect import bisect_left
from collections import Counter
from math import comb, prod
from pathlib import Path

import plain
import plain_weights
from plain import need

import read_rows


def root(tree, i):
    j = i
    while tree[j] >= 0:
        j = tree[j]
    while i != j:
        k = tree[i]
        tree[i] = j
        i = k
    return j


def insert(tree, rows):
    # Add a new label vertex with the prescribed neighbors. It creates no
    # cycle iff those neighbors were in different components.
    a = root(tree, rows[0])
    for i in rows[1:]:
        b = root(tree, i)
        need(a != b, "cycle in row-label incidence graph")
        if tree[b] < tree[a]:
            a, b = b, a
        tree[a] += tree[b]
        tree[b] = a


def scan(lines, p, q, e):
    tree = array("i", [-1]) * len(p)
    sel = bytearray(len(e))
    hist = Counter()
    prev = 1
    for line in lines:
        fields = line.split()
        need(3 <= len(fields) <= 33, "width")
        x, *rows = map(int, fields)
        k = bisect_left(q, x)
        need(prev < x and k < len(q) and q[k] == x, "label order")
        prev = x
        need(len(rows) == e[k], "not the entire support")
        i = -1
        for j in rows:
            need(i < j < len(p), "row order")
            need(pow(p[j], 4, x) == x - 1, "label does not divide row")
            i = j
        insert(tree, rows)
        sel[k] = 1
        hist[len(rows)] += 1
    need(len(hist) > 0, "empty forest")
    return sel, tree, hist


def choices(r, hist):
    components = r - sum((d - 1) * m for d, m in hist.items())
    need(components >= 1, "impossible component count")
    # Given the bit on the parent row of a label, exactly half of its
    # central configurations remain. For odd d both central sizes count.
    n = (1 << components) * prod(
        (((1 + d % 2) * comb(d, d // 2)) // 2) ** m for d, m in hist.items()
    )
    return n, components


def elementary(r, e, sel, tree, hist):
    n, c = choices(r, hist)
    need(sum(x < 0 for x in tree) == c and sum(-x for x in tree if x < 0) == r, "components")
    d = (r + 1) * plain.balanced(len(e), lambda i: (1 + e[i] % 2) if sel[i] else (1 + e[i]))
    h = n.bit_length() - d.bit_length()
    s = h if h >= 0 and n > (d << h) else h - 1
    return dict(
        labels=hist.total(),
        incidences=sum(a * b for a, b in hist.items()),
        sizes=dict(sorted(hist.items())),
        components=c,
        largest=-min(tree),
        choice_bits=n.bit_length(),
        space_bits=d.bit_length(),
        strict_power=s,
        collision_proved=n > d,
    )


def mark_shared(B, r, tree, items):
    # Every compressed row was checked independently. A label may use the
    # binomial price only if each occurrence is in a different component.
    heads = array("I", [r]) * r
    nxt = array("I", [r]) * r
    begin = array("I", [0])
    need(len(items) < 1 << 32, "address size")
    for j, a in enumerate(items, 1):
        if a & read_rows.END:
            begin.append(j)
    need(len(begin) == r + 1 and begin[-1] == len(items), "row boundaries")
    for i in range(r):
        k = root(tree, i)
        nxt[i] = heads[k]
        heads[k] = i
    bad = bytearray(1 + B // 8)
    checked = 0
    for k, i in enumerate(heads):
        if i == r:
            continue
        seen = set()
        while i != r:
            checked += 1
            for j in range(begin[i], begin[i + 1]):
                q = items[j] & (read_rows.END - 1)
                if q in seen:
                    bad[q // 8] = 1
                else:
                    seen.add(q)
            i = nxt[i]
    need(checked == r, "component traversal")
    return bad


def weighted(B, r, q, e, sel, tree, hist, items, s, limit):
    need(1 <= s <= 4096 and 2 <= limit <= 1024, "integer prices")
    bad = mark_shared(B, r, tree, items)
    uniform = Counter([r])
    binom = Counter()
    repeated = 0
    for i, d in enumerate(e):
        if not d or sel[i]:
            continue
        if 2 <= d <= limit:
            if not bad[q[i] // 8]:
                binom[d] += 1
                continue
            repeated += 1
        uniform[d] += 1
    uf = sum(n * plain_weights.uni(d, s) for d, n in uniform.items())
    bf = sum(n * plain_weights.cost(d, s) for d, n in binom.items())
    fc = sum(n * (s * d - (comb(d, d // 2) ** s).bit_length() + 1) for d, n in hist.items())
    T = s * r - uf - bf - fc
    return dict(
        scale=s,
        limit=limit,
        uniform=uniform.total(),
        binomial=binom.total(),
        exceptions=repeated,
        uniform_price=uf,
        binomial_price=bf,
        forest_price=fc,
        T=T,
        strict_power=(T - 1) // s,
        collision_proved=T > 0,
    )


def check(B, p64, e32, groups, rows, fast, s, limit):
    need(17 <= B <= 250_000_000, "bound")
    p = plain.read(p64, "Q")
    e = plain.read(e32, "I")
    if fast:
        import check_product

        stats, q = check_product.arithmetic(B, p, e)
    else:
        stats = plain.check(B, p, e)
        q = plain.alphabet(B)
    with Path(groups).open("r", encoding="ascii") as f:
        sel, tree, hist = scan(f, p, q, e)
    a = elementary(len(p), e, sel, tree, hist)
    result = dict(arithmetic=stats, forest=a)
    lower = a["strict_power"]
    if rows:
        items = plain.read(rows, "I")
        result["individual"] = read_rows.audit(B, p, e, items)
        b = weighted(B, len(p), q, e, sel, tree, hist, items, s, limit)
        lower = max(lower, b["strict_power"])
        result["weighted_forest"] = b
    return dict(
        **result,
        strict_power=lower,
        collision_proved=lower >= 0,
        cpu_seconds=round(time.process_time(), 3),
    )


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("B", type=int)
    cli.add_argument("p64")
    cli.add_argument("e32")
    cli.add_argument("groups")
    cli.add_argument("--rows")
    cli.add_argument("--scale", type=int, default=256)
    cli.add_argument("--limit", type=int, default=192)
    cli.add_argument("--flint", action="store_true")
    cli.add_argument("--control", action="store_true")
    a = cli.parse_args()
    info = check(a.B, a.p64, a.e32, a.groups, a.rows, a.flint, a.scale, a.limit)
    print(json.dumps(info, indent=2))
    if not a.control and not info["collision_proved"]:
        raise SystemExit("inconclusive")
