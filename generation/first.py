#!/usr/bin/env python3
"""Recreate the four data files used in README.md.

No downloaded data, network or other checkout is needed. This is a much
longer job than verifying an existing certificate. An interrupted raw
residue file is never silently accepted. See README.md for the build.
"""

import argparse
import json
import subprocess
import sys
from array import array
from pathlib import Path

from audit_range import receipt, stripe
from combine import join, sha
from plain import need
from regenerate import generate, utc

B = 200_000_000
R = 3_515_085
INPUTS = {
    "all.p64": "8c8d5783715920649fddd625e30feb864d55b9996df234c6a7549a25957f56f3",
    "all.e32": "ee5802f15dcbf6c9fd728a87d6b4f91b50578f280f65f3867b5d8c628b0b3dcc",
    "all.rows": "29749d82ec72859e1cea9fbb3c97141c0548eb1499b507aae1cbf91561e30ec2",
}
FINAL = {
    "bases.p64": "96e6d48cf355cce783231b4365ba84b5db560426d47e2eb5210216262d035810",
    "exponents.e32": "fe0aee7a4fb0b80cd04fb4fafff4ca325e397182b06ce42860be7e36eb438eb1",
    "factors.rows": "8de0a4500dbf8756a0d4b7f1a37ee40918c31c6b23815cfbdf9593d4c180d7da",
    "selection.groups": "58b1c97cb52cf47eae55ae2e90d213fe00e262b1d337c8797eecdcf81362379b",
}


def tasks(folder):
    # Pair numbers 0 to 14 and 16 in the first interval, 0 to 6 in the second.
    for x, y, ids in [(0, 20, [*range(15), 16]), (20, 40, range(7))]:
        sub = folder / f"span_{x}_{y}"
        table = list(stripe(x * 10**12, y * 10**12))
        for k in ids:
            yield sub, table[k]


def verify_files(folder, mapping):
    for f, s in mapping.items():
        need(sha(folder / f) == s, f)
        print(s, " " + str(folder / f), flush=True)


def raw(folder, exe, ids, check):
    data = []
    n = slots = 0
    for i, (where, z) in enumerate(tasks(folder)):
        if ids is not None and i not in ids:
            continue
        if not check:
            where.mkdir(exist_ok=True, parents=True)
            generate(z, where, exe)
        x = receipt(where, z)
        n += x["bases"]
        slots += x["slots"]
        data.append(where / f"{z[4]}_{z[5]}.p")
    print("RAW", len(data), "bases", n, "slots", slots, flush=True)
    if ids is None:
        need(len(data) == 23 and n == 4639822, "initial list")
    return data


def run(folder, name, *args):
    print(utc(), name, *args, flush=True)
    subprocess.run([str(folder / name), *map(str, args)], check=True)


def build(bins, folder, files):
    folder.mkdir()
    parts = []
    for i in range(0, len(files), 3):
        dest = folder / f"part{i}"
        run(bins, "tally", B, dest, *files[i : i + 3])
        parts.append(str(dest))
    stats = join(str(folder / "all"), parts)
    need(stats["r"] == 4639822, "merge")
    print(json.dumps(stats), flush=True)
    run(bins, "rows", B, folder / "all.p64", folder / "all.e32", folder / "all.rows")


def choose(bins, src, folder):
    verify_files(src, INPUTS)
    folder.mkdir()
    run(
        bins,
        "trim",
        B,
        src / "all.p64",
        src / "all.rows",
        folder / "bases",
        50000,
        1000,
        64,
        "standard",
    )
    (folder / "bases.e32").rename(folder / "exponents.e32")
    (folder / "bases.rows").rename(folder / "factors.rows")
    run(
        bins,
        "centers",
        B,
        R,
        folder / "exponents.e32",
        folder / "factors.rows",
        folder / "selection.groups",
        50000,
        12,
        1,
        128,
    )
    verify_files(folder, FINAL)
    print(utc(), "Recreated. Verify the arithmetic separately as in README.md.", flush=True)


if __name__ == "__main__":
    need(
        __debug__
        and sys.byteorder == "little"
        and array("I").itemsize == 4
        and array("Q").itemsize == 8,
        "environment",
    )
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("output", type=Path)
    cli.add_argument("--bin", type=Path, default=Path.cwd(), help="compiled programs")
    cli.add_argument("--raw", type=Path, help="directory containing span_0_20 and span_20_40")
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument(
        "--only",
        nargs="+",
        type=int,
        choices=range(23),
        help="generate specified raw files, then stop",
    )
    modes.add_argument("--audit", action="store_true", help="audit all raw files and stop")
    modes.add_argument(
        "--from-raw", action="store_true", help="start from all 23 completed files"
    )
    modes.add_argument(
        "--from-merged", type=Path, help="start from the three hash-checked intermediate files"
    )
    modes.add_argument(
        "--check", action="store_true", help="only compare file digests in output/final"
    )
    a = cli.parse_args()
    root = a.output
    bins = a.bin.resolve()
    if a.check:
        verify_files(root / "final", FINAL)
        sys.exit(0)
    if not a.audit:
        root.mkdir(parents=True, exist_ok=True)
    stage = a.from_merged or root / "intermediate"
    if not a.from_merged:
        files = raw(a.raw or root, bins / "choose", a.only, a.audit or a.from_raw)
        if a.only or a.audit:
            sys.exit(0)
        build(bins, stage, files)
    choose(bins, stage, root / "final")
