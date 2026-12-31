#!/usr/bin/env python3
"""Compare row utilities with a small exact trial table."""

import argparse
import json
import subprocess
from array import array
from collections import Counter
from math import isqrt
from pathlib import Path
from tempfile import TemporaryDirectory

import plain
from plain import need

import read_rows


def trial(n):
    return n > 1 and all(n % d for d in range(2, isqrt(n) + 1))


B = 40001
END = 1 << 31


def build():
    labels = [q for q in range(17, B + 1, 8) if trial(q)]
    items = []
    for p in range(3, 48000, 2):
        if not trial(p):
            continue
        v = (p**4 + 1) // 2
        factors = []
        for q in labels:
            while v % q == 0:
                factors.append(q)
                v //= q
            if v == 1:
                break
        if v == 1:
            items.append((p, factors))
    return items, labels


def table(data, labels):
    p = array("Q", [x for x, row in data])
    cnt = Counter(q for _, row in data for q in row)
    e = array("I", [cnt[q] for q in labels])
    f = array("I")
    for x, row in data:
        f.extend(row)
        f[-1] |= END
    return p, e, f


def run(bins):
    data, q = build()
    need(len(data) == 53 and len(q) == 1029, "reference")
    p, e, f = table(data, q)
    info = read_rows.audit(B, p, e, f)
    need(info["repeated_entries"] and sum(x > 0 for x in e) == 122, "coverage")
    failures = 0

    def reject(*args):
        nonlocal failures
        try:
            read_rows.audit(B, *args)
        except ValueError:
            failures += 1
            return
        raise AssertionError("corrupt table accepted")

    reject(p, e, f[:-1])
    reject(p[:-1], e, f)
    reject(p, e[:-1], f)
    for a in [1, 2, 9, 5, 2**50 + 1]:
        z = p[:]
        z[0] = a
        reject(z, e, f)
    for t in [0, 1, 41, 17 | END, 40009 | END, 33 | END, 9 | END, 57 | END, 41 | END | 4]:
        z = f[:]
        z[0] = t
        reject(p, e, z)
    z = e[:]
    z[0] -= 1
    z[1] += 1
    reject(p, z, f)
    z = f[:]
    z[0], z[1] = z[1], z[0]
    reject(p, e, z)
    z = f[:]
    z[-1] ^= END
    reject(p, e, z)
    z = f[:]
    z[5], z[6] = (z[6] & ~END), z[5] | END
    reject(p, e, z)
    with TemporaryDirectory() as wd:

        def path(name):
            return Path(wd, name)

        def invoke(program, *args, ok=True):
            nonlocal failures
            done = subprocess.run(
                [str(bins / program), *map(str, args)],
                cwd=wd,
                capture_output=True,
                text=True,
                timeout=60,
            )
            if ok:
                need(done.returncode == 0, done.stderr)
            else:
                need(
                    done.returncode == 1 and done.stderr.startswith("ERROR "),
                    f"{program} rejection {done.stderr}",
                )
                failures += 1

        def save(k, data):
            a, b, rows = table(data, q)
            path(k + ".p64").write_bytes(a.tobytes())
            path(k + ".e32").write_bytes(b.tobytes())
            invoke("rows", B, k + ".p64", k + ".e32", k + ".rows")
            need(path(k + ".rows").read_bytes() == rows.tobytes(), "wrong exact rows")

        save("all", data)
        args = []
        for i in range(4):
            k = str(i)
            save(k, data[i::4])
            args.extend([k + ".p64", k + ".rows"])
        invoke("merge_rows", "all.p64", "joined", *args)
        need(path("joined").read_bytes() == f.tobytes(), "merge")
        invoke("merge_rows", "all.p64", "joined", *args, ok=False)
        invoke("merge_rows", "all.p64", "no", "0.p64", "0.rows", ok=False)
        invoke("merge_rows", "all.p64", "twice", *args, *args[:2], ok=False)
        for k, bs in enumerate(
            [b"", f.tobytes()[:-1], f.tobytes() + b"x", f.tobytes() + f.tobytes()]
        ):
            path("bad").write_bytes(bs)
            invoke("merge_rows", "all.p64", "bad" + str(k), "all.p64", "bad", ok=False)
        invoke("rows", B, "all.p64", "all.e32", "all.rows", ok=False)
        z = e[:]
        z[1] += 1
        path("extra").write_bytes(z.tobytes())
        invoke("rows", B, "all.p64", "extra", "badrow", ok=False)
        z = p[:]
        z[0] = z[1]
        path("unordered").write_bytes(z.tobytes())
        invoke("rows", B, "unordered", "all.e32", "badp", ok=False)
        for cut in [B + 1, 17]:
            dest = "copy" + str(cut)
            invoke("trim", B, "all.p64", "all.rows", dest, cut, 1000, 0)
            need(
                path(dest + ".p64").read_bytes() == p.tobytes()
                and path(dest + ".e32").read_bytes() == e.tobytes(),
                "copy",
            )
            invoke("trim", B, "all.p64", "all.rows", dest, cut, 1000, 0, ok=False)
            dest = "kept" + str(cut)
            invoke("trim", B, "all.p64", "all.rows", dest, cut, 2000, 1)
            retained = set(plain.read(path(dest + ".p64"), "Q"))
            a, b, _ = table([(x, g) for x, g in data if x in retained], q)
            need(
                0 < len(retained) < len(p)
                and path(dest + ".p64").read_bytes() == a.tobytes()
                and path(dest + ".e32").read_bytes() == b.tobytes(),
                "after deletion",
            )
    return dict(primes=len(p), words=len(f), repeated=info["repeated_entries"], rejected=failures)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--bin", type=Path, default=Path.cwd())
    print(json.dumps(run(cli.parse_args().bin.resolve())))
