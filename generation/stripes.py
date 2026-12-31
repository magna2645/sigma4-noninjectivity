#!/usr/bin/env python3
"""Broader wheels for the same local sigma_4 search.
The left endpoint is exclusive. The right endpoint is inclusive.
One directory per interval, bound, wheel and split count.
A check of these logs is separate from the proof of a product identity.
"""

import argparse
import json
import subprocess
import sys
from array import array
from math import gcd
from pathlib import Path

from audit_range import receipt
from combine import sha
from regenerate import generate


def split(L, H, B, W, count):
    assert 0 <= L < H <= (1 << 50) and 17 <= B <= 2**30 and H - L >= W
    assert W in (210, 2310, 30030)
    a = [i for i in range(1, W) if gcd(i, W) == 1]
    assert count >= 1 and len(a) % count == 0
    step = len(a) // count
    for j in range(0, len(a), step):
        u = a[j : j + step]
        yield (L + 1, H + 1, B, W, u[0], a[j + step] if j + step < len(a) else W, u)


def expected(L, H, W):
    # Inclusion-exclusion for multiples of the primes in the wheel.
    b = {1: 1}
    for p in (2, 3, 5, 7, 11, 13):
        if W % p == 0:
            b.update({m * p: -c for m, c in b.items()})
    assert max(b) == W
    return sum(c * (H // m - L // m) for m, c in b.items())


def read_parts(d, L, H, B, W, parts, ids):
    segments = list(split(L, H, B, W, parts))
    data = [receipt(d, segments[k]) for k in ids]
    slots = sum(r["slots"] for r in data)
    complete = sorted(ids) == list(range(parts))
    if complete:
        assert slots == expected(L, H, W)
    return dict(
        low_open=L,
        high_closed=H,
        B=B,
        W=W,
        parts=parts,
        ids=ids,
        complete=complete,
        slots=slots,
        bases=sum(r["bases"] for r in data),
        candidates=sum(r["candidates"] for r in data),
        cpu=round(sum(r["cpu"] for r in data), 4),
        stripes=data,
    )


def tally(d, a, out, exe):
    files = [d / f"{r['first']}_{r['end']}.p" for r in a["stripes"]]
    roots = (".p64", ".e32", ".log", ".audit", ".stamp")
    assert all(not Path(out + k).exists() for k in roots)
    with Path(out + ".log").open("x") as f:
        subprocess.run(
            [exe, str(a["B"]), out, *files], check=True, stdout=f, stderr=subprocess.STDOUT
        )
    v = array("Q", Path(out + ".p64").read_bytes())
    assert len(v) == a["bases"] and all(x < y for x, y in zip(v, v[1:]))
    # Every saved input was grouped by residue; compare its full sequence.
    groups = {r["residue"]: array("Q") for x in a["stripes"] for r in x["records"]}
    for u in v:
        groups[u % a["W"]].append(u)
    for name, x in zip(files, a["stripes"], strict=True):
        assert name.read_bytes() == b"".join(groups[r["residue"]].tobytes() for r in x["records"])
    with Path(out + ".audit").open("x") as f:
        print(json.dumps(a, indent=2), file=f)
    with Path(out + ".stamp").open("x") as f:
        for k in roots[:-1]:
            print(sha(out + k), " " + out + k, file=f)
    print("CHECK SEPARATELY", out, a["bases"], flush=True)


if __name__ == "__main__":
    if not __debug__ or sys.byteorder != "little" or array("Q").itemsize != 8:
        raise RuntimeError("assertions needed, little endian")
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("dir", type=Path)
    ap.add_argument("low", type=int)
    ap.add_argument("high", type=int)
    ap.add_argument("--bound", type=int, default=200_000_000)
    ap.add_argument("--wheel", type=int, choices=(210, 2310, 30030), default=30030)
    ap.add_argument("--parts", type=int, default=48)
    ap.add_argument("--ids", type=int, nargs="+", help="zero-based indices, default all")
    action = ap.add_mutually_exclusive_group(required=True)
    action.add_argument("--make", action="store_true", help="run the finite list of segments")
    action.add_argument(
        "--audit", action="store_true", help="print checked JSON on completed segments"
    )
    action.add_argument("--sum", type=str, help="verify inputs and tally to a fresh prefix")
    ap.add_argument("--choose", default="./choose")
    ap.add_argument("--tally", default="./tally")
    c = ap.parse_args()
    s = (c.low, c.high, c.bound, c.wheel, c.parts)
    parts = list(split(*s))
    ids = list(range(c.parts)) if c.ids is None else c.ids
    assert ids and sorted(ids) == sorted(set(ids)) and 0 <= min(ids) <= max(ids) < len(parts)
    if c.make:
        c.dir.mkdir(exist_ok=True)
        for i in ids:
            generate(parts[i], c.dir, c.choose)
    else:
        a = read_parts(c.dir, *s, ids)
        if c.audit:
            print(json.dumps(a, indent=2))
        if c.sum:
            tally(c.dir, a, c.sum, c.tally)
