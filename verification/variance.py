#!/usr/bin/env python3
"""Forest criterion with a variance bound.

Every label is accounted for with exact integers. Use --control only
for negative controls. See ../proof/forest.md for the mathematical proof.
"""

import argparse
import json
import time
from array import array
from collections import Counter
from math import comb
from pathlib import Path

import plain
import plain_weights
from plain import need

import forest_check as forest
import read_rows


def repeats(B, tree, items, q, sel):
    # For unselected q compute sum_c m_c(m_c-1) over components c.
    # Including q twice in the same row is allowed. Equal component
    # occurrences may give correlated contributions and must not be
    # treated as independent coin flips.
    r = len(tree)
    skip = bytearray(B // 8 + 1)
    for t, flag in zip(q, sel, strict=True):
        if flag:
            skip[t // 8] = 1
    first = array("I", [r]) * r
    nxt = array("I", [r]) * r
    begin = array("I", [0])
    need(len(items) < 2**32, "word indexing")
    for j, word in enumerate(items, 1):
        if word & read_rows.END:
            begin.append(j)
    need(len(begin) == r + 1 and begin[-1] == len(items), "rows")
    for v in range(r):
        root = forest.root(tree, v)
        nxt[v] = first[root]
        first[root] = v
    extra = Counter()
    count = 0
    for row in first:
        if row == r:
            continue
        local = {}
        while row != r:
            for u in range(begin[row], begin[row + 1]):
                t = items[u] & (read_rows.END - 1)
                if skip[t // 8]:
                    continue
                h = local.get(t, 0)
                if h:
                    extra[t] += 2 * h
                local[t] = h + 1
            row = nxt[row]
            count += 1
    need(count == r, "component size")
    return extra


def gaussian(Q, s):
    # Var <= Q/4. 2*pi*e < 171/10 gives the ratio 57(3Q+1)/40.
    # ceil((s/2) log2(57(3Q+1)/40)) by exact powers.
    k = ((pow(57 * (3 * Q + 1), s) - 1) // pow(40, s)).bit_length()
    return (k + 1) // 2


def prices(r, tree, sel, q, e, hist, extra, s, limit):
    need(2 <= limit <= 512 and 1 <= s <= 2048, "options")
    rep = Counter()
    bi = Counter()
    for i, d in enumerate(e):
        if not d or sel[i]:
            continue
        z = extra.get(q[i], 0)
        need(0 <= z <= d * (d - 1), "squares")
        if 2 <= d <= limit and z == 0:
            bi[d] += 1
        else:
            rep[d, d + z] += 1
    mass = sum(v * v for v in tree if v < 0)
    need(r <= mass <= r * r, "components")
    rep[r, mass] += 1
    uf, vf, ns = 0, 0, 0
    for (d, Q), n in rep.items():
        a = plain_weights.uni(d, s)
        b = gaussian(Q, s)
        uf += a * n
        vf += min(a, b) * n
        if b < a:
            ns += n
    bf = sum(n * plain_weights.cost(d, s) for d, n in bi.items())
    cf = sum(n * (s * d - pow(comb(d, d // 2), s).bit_length() + 1) for d, n in hist.items())
    T = s * r - bf - cf - vf
    return dict(
        scale=s,
        limit=limit,
        binomial=bi.total(),
        gaussian=ns,
        uniform=rep.total() - ns,
        selected=hist.total(),
        square_sum_for_two=mass,
        other_recurrent=len(extra),
        central_charge=cf,
        binomial_charge=bf,
        remaining_charge=vf,
        without_variance=T + vf - uf,
        gain=uf - vf,
        T=T,
        strict_power=(T - 1) // s,
        collision_proved=T > 0,
    )


def verify(a):
    B = a.B
    p = plain.read(a.p64, "Q")
    e = plain.read(a.e32, "I")
    items = plain.read(a.rows, "I")
    t = read_rows.audit(B, p, e, items)
    if a.flint:
        from flint import fmpz

        need(all(fmpz(x).is_prime() for x in p), "not prime")
    else:
        need(all(plain.prime(x) for x in p), "not prime")
    q = plain.alphabet(B)
    if a.groups:
        with Path(a.groups).open("r", encoding="ascii") as f:
            sel, tree, hist = forest.scan(f, p, q, e)
    else:
        sel, tree, hist = bytearray(len(q)), array("i", [-1]) * len(p), Counter()
    basic = forest.elementary(len(p), e, sel, tree, hist)
    extra = repeats(B, tree, items, q, sel)
    cost = prices(len(p), tree, sel, q, e, hist, extra, a.scale, a.limit)
    return dict(
        B=B,
        r=len(p),
        smallest=p[0],
        largest=p[-1],
        arithmetic=t,
        forest=basic,
        variance=cost,
        cpu_seconds=round(time.process_time(), 4),
    )


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("B", type=int)
    parser.add_argument("p64")
    parser.add_argument("e32")
    parser.add_argument("rows")
    parser.add_argument("--groups")
    parser.add_argument("--flint", action="store_true")
    parser.add_argument("--scale", type=int, default=256)
    parser.add_argument("--limit", type=int, default=192)
    parser.add_argument("--control", action="store_true")
    cli = parser.parse_args()
    info = verify(cli)
    print(json.dumps(info, indent=2))
    if not cli.control and not info["variance"]["collision_proved"]:
        raise SystemExit("inconclusive")
