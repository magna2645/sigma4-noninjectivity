#!/usr/bin/env python3
"""Audit one or more pairs of completed residue classes for choose.cpp.

This is a log consistency check. Primality and the product identities are
verified from the selected subsets separately, with trial.cpp or Python.
"""

import argparse
import hashlib
import json
import sys
from array import array
from datetime import datetime
from functools import lru_cache
from math import gcd
from pathlib import Path


def stripe(low, high, B=200_000_000, W=210):
    assert 0 <= low < high <= 2**50 and 17 <= B <= 2**30
    residues = [a for a in range(1, W) if gcd(a, W) == 1]
    assert len(residues) == 48
    for i in range(0, len(residues), 2):
        first = residues[i]
        stop = residues[i + 2] if i + 2 < len(residues) else W
        yield low + 1, high + 1, B, W, first, stop, residues[i : i + 2]


def column(line, key, typ=int):
    fields = line.split()
    assert fields.count(key) == 1
    return typ(fields[1 + fields.index(key)])


@lru_cache(maxsize=None)
def root_count(bound):
    if bound == 200_000_000:
        return 2769459
    from plain import alphabet

    q = alphabet(bound)
    n = len(q)
    for a in q:
        if a * a > bound:
            break
        v = a * a
        while v <= bound:
            n += 1
            v *= a
    return n


def receipt(path, t):
    lo, hi, b, w, a, c, rows = t
    f = path / f"{a}_{c}"
    cmd = f.with_suffix(".out").read_text().splitlines()
    err = f.with_suffix(".err").read_text().splitlines()
    assert len(cmd) == 2 and len(err) == 1 + len(rows)
    assert (
        cmd[0]
        == f"range {lo} {hi} threshold {b} wheel {w} start {a} end {c} block 1048576 L1 32768"
    )
    assert column(err[0], "root_pairs") == root_count(b)
    data = f.with_suffix(".p").read_bytes()
    sha = hashlib.sha256(data).hexdigest()
    assert sha == f.with_suffix(".ok").read_text().split()[0]
    raw = array("Q", data)
    prev = x = 0
    report = []
    for line, r in zip(err[1:], rows, strict=True):
        assert column(line, "residue") == r and column(line, "through") == c
        y = column(line, "accepted")
        assert prev <= y <= len(raw)
        last = lo - 1
        for p in raw[prev:y]:
            assert last < p < hi and p % w == r
            last = p
        slots = (hi - 1 - r) // w - (lo - 1 - r) // w
        x += slots
        assert x == column(line, "tested")
        report.append(dict(residue=r, slots=slots, bases=y - prev))
        prev = y
    n = column(cmd[1], "primes")
    assert n == prev == len(raw) and x == column(cmd[1], "slots")
    m = column(cmd[1], "candidates")
    assert 0 <= n <= m <= x
    clock = f.with_suffix(".time").read_text().splitlines()
    assert len(clock) == 2 or len(clock) >= 5
    start = datetime.fromisoformat(clock[0])
    end = datetime.fromisoformat(clock[-1])
    assert start <= end
    return dict(
        first=a,
        end=c,
        sha256=sha,
        candidates=m,
        bases=n,
        slots=x,
        records=report,
        cpu=column(cmd[1], "cpu", float),
        start=clock[0],
        finish=clock[-1],
        wall=int((end - start).total_seconds()),
    )


def audit(folder, low, high, begin=0, stop=24):
    assert 0 <= begin < stop <= 24
    parts = list(stripe(low, high))
    rows = [receipt(folder, v) for v in parts[begin:stop]]
    return dict(
        B=200_000_000,
        W=210,
        low_open=low,
        high_closed=high,
        begin=begin,
        stop=stop,
        pairs=rows,
        slots=sum(v["slots"] for v in rows),
        bases=sum(v["bases"] for v in rows),
        candidates=sum(v["candidates"] for v in rows),
        cpu=round(sum(v["cpu"] for v in rows), 3),
    )


if __name__ == "__main__":
    if not __debug__ or sys.byteorder != "little" or array("Q").itemsize != 8:
        raise RuntimeError("keep assertions enabled on little endian")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("dir", type=Path)
    cli.add_argument("low", type=int)
    cli.add_argument("high", type=int)
    cli.add_argument("--begin", type=int, default=0)
    cli.add_argument("--stop", type=int, default=24)
    c = cli.parse_args()
    print(json.dumps(audit(c.dir, c.low, c.high, c.begin, c.stop), indent=2))
