#!/usr/bin/env python3
"""End-to-end small control for family.py."""

import json
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory

from plain import need


def test(bins, workspace):
    src = Path(__file__).resolve().parent
    plan = src / "families" / "control.json"
    passes = rejects = 0

    def run(tag, *args, positive=True):
        nonlocal passes, rejects
        cmd = [sys.executable, "-B", "-S", src / "family.py", plan, tag, "--bin", bins, *args]
        t = subprocess.run(cmd, capture_output=True, text=True, cwd=workspace, timeout=240)
        need((t.returncode == 0) == positive, (cmd, t.stdout[-500:], t.stderr[-500:]))
        if positive:
            passes += 1
        else:
            rejects += 1

    run("a")
    run("a", "--audit")
    old = plan
    cfg = json.loads(plan.read_text())
    cfg["intervals"][0].append(cfg["sieve"])
    cfg["sieve"] += 100
    plan = workspace / "mixed.json"
    plan.write_text(json.dumps(cfg))
    run("a", "--audit")
    cfg["intervals"][0][-1] = cfg["sieve"] + 1
    plan.write_text(json.dumps(cfg))
    run("a", "--audit", positive=False)
    cfg["intervals"][0].append(10)
    plan.write_text(json.dumps(cfg))
    run("a", "--audit", positive=False)
    plan = old
    run("a", "--only", "3", "0")
    run("b", "--from-raw", "--raw", "a")
    run(
        "c",
        "--tables",
        "b/intermediate/part2.p64",
        "b/intermediate/part2.rows",
        "--tables",
        "a/intermediate/part0.p64",
        "a/intermediate/part0.rows",
    )
    run("d", "--filtered", "b/filtered")
    for f in "abcd":
        run(f, "--check")
    cfg = json.loads(old.read_text())
    plan = workspace / "trimmed.json"
    for length in (3, 4):
        cfg["trim"] = [cfg["bound"] + 1, 1000, 0, "standard"][:length]
        cfg["final"] = json.loads(old.read_text())["final"]
        if length == 3:
            del cfg["final"]["factors.rows"]
        plan.write_text(json.dumps(cfg))
        tag = f"trim{length}"
        run(tag, "--filtered", "b/filtered")
        run(tag, "--check")
        need((workspace / tag / "final/factors.rows").exists() == (length == 4), "rows")
    cfg.update(trim=cfg["trim"][:3], centers=[1])
    plan.write_text(json.dumps(cfg))
    run("badtrim", "--filtered", "b/filtered", positive=False)
    cfg.update(trim=[1, 1], centers=None)
    plan.write_text(json.dumps(cfg))
    run("badlength", "--filtered", "b/filtered", positive=False)
    plan = old
    run("a", "--only", "0", "0", positive=False)
    run("a", "--only", "4", positive=False)
    run("a", "--filtered", "b/filtered", positive=False)
    (workspace / "b" / "filtered.rows").write_bytes(b"")
    run("e", "--filtered", "b/filtered", positive=False)
    (workspace / "a" / "final" / "bases.p64").write_bytes(b"")
    run("a", "--check", positive=False)
    print("PASS", passes, "accepted", rejects, "rejected")


if __name__ == "__main__":
    with TemporaryDirectory() as folder:
        test(Path(sys.argv[1]).resolve(), Path(folder))
