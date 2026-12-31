#!/usr/bin/env python3
"""Recreate a documented finite input family.

The final verifier does not use this program. See README.md.
"""

import argparse
import json
import shutil
import sys
from array import array
from pathlib import Path

from audit_range import receipt
from plain import need
from regenerate import generate, utc
from stripes import split

from first import run, verify_files


def specs(plan, root):
    for interval in plan["intervals"]:
        lo, hi, W, parts, take, *override = interval
        need(len(override) <= 1, "one sieve per interval")
        sieve = override[0] if override else plan["sieve"]
        need(17 <= sieve <= plan["sieve"], "sieve bound")
        name = ("span" if W == 210 else "wheel") + f"_{lo}_{hi}"
        sections = list(split(lo * 10**12, hi * 10**12, sieve, W, parts))
        need(0 < take <= len(sections), "interval")
        for z in sections[:take]:
            yield root / name, z


def make_raw(plan, root, bins, ids=None, existing=False):
    sections = list(specs(plan, root))
    if ids is not None:
        need(
            len(set(ids)) == len(ids) > 0 and min(ids) >= 0 and max(ids) < len(sections),
            "indices",
        )
    total = slots = 0
    result = []
    for i, (folder, z) in enumerate(sections):
        if ids is not None and i not in ids:
            continue
        if not existing:
            folder.mkdir(exist_ok=True, parents=True)
            generate(z, folder, bins / "choose")
        record = receipt(folder, z)
        total += record["bases"]
        slots += record["slots"]
        result.append(folder / f"{z[4]}_{z[5]}.p")
    print("RAW", len(result), "bases", total, "slots", slots, flush=True)
    if ids is None:
        need(total == plan["raw_count"], "raw count")
    return result


def make_tables(plan, bins, out, files):
    out.mkdir()
    size = plan["batch_size"]
    need(size >= 1, "batch size")
    tables = []
    for i in range(0, len(files), size):
        name = out / f"part{i}"
        run(bins, "tally", plan["sieve"], name, *files[i : i + size])
        p, e, m = [name.with_suffix(x) for x in [".p64", ".e32", ".rows"]]
        run(bins, "rows", plan["sieve"], p, e, m)
        tables.append((p, m))
    return tables


def check_filter(plan, stem):
    verify_files(stem.parent, {stem.name + ext: d for ext, d in plan["filtered"].items()})
    need(Path(str(stem) + ".p64").stat().st_size == 8 * plan["filtered_count"], "filtered count")


def collect(plan, bins, stem, tables):
    files = [x for pair in tables for x in pair]
    need(len(files) > 0 and len(files) % 2 == 0, "table arguments")
    run(bins, "collect", plan["bound"], plan["max_prime"], stem, *files)
    check_filter(plan, stem)


def finish(plan, bins, stem, out):
    check_filter(plan, stem)
    out.mkdir()
    p, e, m = [Path(str(stem) + x) for x in [".p64", ".e32", ".rows"]]
    B, r = plan["bound"], plan["count"]
    if plan.get("trim"):
        # Three parameters ask trim to return only p and e. The optional
        # fourth parameter enables row output for proofs needing it.
        need(len(plan["trim"]) in (3, 4), "trim parameter count")
        want_rows = len(plan["trim"]) == 4
        need(want_rows or not plan.get("centers"), "centers need rows")
        run(bins, "trim", B, p, m, out / "bases", *plan["trim"])
        (out / "bases.e32").rename(out / "exponents.e32")
        if want_rows:
            (out / "bases.rows").rename(out / "factors.rows")
    else:
        for src, dest in zip(
            [p, e, m], ["bases.p64", "exponents.e32", "factors.rows"], strict=True
        ):
            shutil.copyfile(src, out / dest)
    need((out / "bases.p64").stat().st_size == r * 8, "final count")
    if plan.get("centers"):
        run(
            bins,
            "centers",
            B,
            r,
            out / "exponents.e32",
            out / "factors.rows",
            out / "selection.groups",
            *plan["centers"],
        )
    verify_files(out, plan["final"])
    print(utc(), "Recreated. Verify the arithmetic separately.", flush=True)


def main():
    need(
        __debug__
        and sys.byteorder == "little"
        and array("I").itemsize == 4
        and array("Q").itemsize == 8,
        "environment",
    )
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("plan", type=Path)
    cli.add_argument("output", type=Path)
    cli.add_argument("--bin", type=Path, default=Path.cwd(), help="compiled programs")
    cli.add_argument("--raw", type=Path, help="directory with subdirectories for intervals")
    modes = cli.add_mutually_exclusive_group()
    modes.add_argument(
        "--only", nargs="+", type=int, help="generate specified 0-based raw files, then stop"
    )
    modes.add_argument("--audit", action="store_true", help="audit all raw files and stop")
    modes.add_argument("--from-raw", action="store_true", help="use existing audited raw files")
    modes.add_argument(
        "--tables",
        nargs=2,
        type=Path,
        action="append",
        help="repeat for each input pair of .p64 and .rows",
    )
    modes.add_argument("--filtered", type=Path, help="use existing filtered prefix")
    modes.add_argument(
        "--check", action="store_true", help="compare only final digests in output/final"
    )
    a = cli.parse_args()
    plan = json.loads(a.plan.read_text())
    root, bins = a.output, a.bin.resolve()
    if a.check:
        verify_files(root / "final", plan["final"])
        return
    if not a.audit:
        root.mkdir(exist_ok=True, parents=True)
    stem = a.filtered or root / "filtered"
    if not a.filtered:
        tables = a.tables
        if not tables:
            files = make_raw(plan, a.raw or root, bins, a.only, a.audit or a.from_raw)
            if a.only or a.audit:
                return
            tables = make_tables(plan, bins, root / "intermediate", files)
        collect(plan, bins, stem, tables)
    finish(plan, bins, stem, root / "final")


if __name__ == "__main__":
    main()
