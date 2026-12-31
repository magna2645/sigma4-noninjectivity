#!/usr/bin/env python3
"""Regenerate a subset from a finite search interval.

The final certificates are checked without this program. Endpoints are
ordinary integers. The interval is open on the left, closed on the right.
Run with --help. A fresh directory holds a single interval. Re-running
uses only completed, checked residue pairs. No network access or scheduler.
"""

import argparse
import json
import subprocess
import sys
from array import array
from datetime import datetime, timezone
from pathlib import Path

from audit_range import audit, receipt, stripe
from combine import join, sha

B = 200_000_000


def utc():
    return datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def generate(z, out, exe):
    lo, hi, b, w, a, c, _ = z
    base = out / f"{a}_{c}"
    if not base.with_suffix(".ok").exists():
        data = base.with_suffix(".p")
        assert not data.exists(), ("preserve incomplete data, choose a fresh directory", data)
        with (
            base.with_suffix(".out").open("x") as o,
            base.with_suffix(".err").open("x") as e,
            base.with_suffix(".time").open("x") as t,
        ):
            print(utc(), file=t, flush=True)
            subprocess.run(
                [exe, *map(str, (lo, hi, b, w, data, a, c))], check=True, stdout=o, stderr=e
            )
            print(utc(), file=t)
        with base.with_suffix(".ok").open("x") as o:
            print(sha(data), " " + str(data), file=o)
    r = receipt(out, z)
    print("pair", a, c, r["slots"], r["bases"], r["sha256"], flush=True)


def finish(out, low, high, exe, size):
    chunks = list(stripe(low, high))
    report = audit(out, low, high)
    assert report["bases"] > 0
    assert report["slots"] == sum(
        (high - residue) // 210 - (low - residue) // 210 for z in chunks for residue in z[-1]
    )
    root = out / "accounting"
    root.mkdir()
    full = root / "all"
    names = []
    for i in range(0, len(chunks), size):
        prefix = root / f"part{i}"
        group = [out / f"{a}_{c}.p" for _, _, _, _, a, c, _ in chunks[i : i + size]]
        with prefix.with_suffix(".log").open("x") as log:
            subprocess.run(
                [exe, str(B), prefix, *group], check=True, stdout=log, stderr=subprocess.STDOUT
            )
        names.append(str(prefix))
        print("part", i, "files", len(group), flush=True)
    merged = join(str(full), names)
    assert merged["r"] == report["bases"] and merged["odd_labels"] == 2769023
    # Check that the tallied sequence is exactly the disjoint union in the audit.
    p = array("Q", full.with_suffix(".p64").read_bytes())
    index = {residue: array("Q") for z in chunks for residue in z[-1]}
    for v in p:
        index[v % 210].append(v)
    for _, _, _, _, a, c, res in chunks:
        assert any(index[x] for x in res)
        assert (index[res[0]] + index[res[1]]).tobytes() == (out / f"{a}_{c}.p").read_bytes()
    with (root / "audit.json").open("x") as f:
        print(json.dumps(dict(audit=report, merge=merged), indent=2), file=f)
    print("CHECK SEPARATELY", full, merged["r"], merged["output"], flush=True)


if __name__ == "__main__":
    if (
        not __debug__
        or sys.byteorder != "little"
        or array("Q").itemsize != 8
        or array("I").itemsize != 4
    ):
        raise RuntimeError("little endian, usual fixed-width types, assertions on")
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("low", type=int, help="exclusive lower bound")
    cli.add_argument("high", type=int, help="inclusive upper bound")
    cli.add_argument("--choose", default="./choose")
    cli.add_argument("--tally", default="./tally")
    cli.add_argument(
        "--group", type=int, default=3, help="number of residue pairs in each partial tally"
    )
    mode = cli.add_mutually_exclusive_group()
    mode.add_argument(
        "--only",
        type=int,
        nargs="+",
        choices=range(24),
        help="generate these pairs only, no tally",
    )
    mode.add_argument(
        "--finish",
        action="store_true",
        help="audit all 24 saved pairs and tally, without generation",
    )
    c = cli.parse_args()
    assert 1 <= c.group <= 24
    chunks = list(stripe(c.low, c.high))
    c.output.mkdir(exist_ok=True)
    if not c.finish:
        ids = c.only if c.only is not None else range(len(chunks))
        assert len(ids) == len(set(ids))
        for i in ids:
            generate(chunks[i], c.output, c.choose)
    if c.only is None:
        finish(c.output, c.low, c.high, c.tally, c.group)
