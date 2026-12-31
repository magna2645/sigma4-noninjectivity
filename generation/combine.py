#!/usr/bin/env python3
"""Merge known sigma_4 exponent tables at the same q bound.

Inputs: output prefix followed by one or more pairs as prefixes.
Creates output.p64 and output.e32. Recheck the result with trial.cpp or
check_product.py, with the same B as was used for the input tables.
"""

import argparse
import hashlib
import heapq
import json
import sys
import time
from array import array
from pathlib import Path


def sha(path):
    with Path(path).open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def read(prefix, tag, code):
    path = prefix + tag
    r = array(code, Path(path).read_bytes())
    assert len(r) > 0
    return r


def info(prefix):
    return {k: sha(prefix + k) for k in (".p64", ".e32")}


def join(out, inputs):
    assert inputs and len(set(inputs)) == len(inputs)
    assert not any(Path(out + k).exists() for k in (".p64", ".e32"))
    before = {k: info(k) for k in inputs}
    powers = None
    lists = []
    n = 0
    for pref in inputs:
        p = read(pref, ".p64", "Q")
        lists.append(p)
        n += len(p)
        e = read(pref, ".e32", "I")
        if powers is None:
            powers = e
        else:
            powers = array("I", (x + y for x, y in zip(powers, e, strict=True)))
    assert powers is not None
    values = array("Q")
    last = 1
    for p in heapq.merge(*lists):
        assert p > last and p % 2 == 1
        values.append(p)
        last = p
    assert len(values) == n and before == {k: info(k) for k in inputs}
    for tag, data in [(".p64", values), (".e32", powers)]:
        with open(out + tag, "xb") as f:
            data.tofile(f)
    return dict(
        r=n,
        smallest=values[0],
        largest=values[-1],
        odd_labels=len(powers),
        odd_used=sum(a > 0 for a in powers),
        inputs=before,
        output=info(out),
    )


if __name__ == "__main__":
    if (
        not __debug__
        or sys.byteorder != "little"
        or array("Q").itemsize != 8
        or array("I").itemsize != 4
    ):
        raise RuntimeError("use a little-endian machine, assertions on")
    c = argparse.ArgumentParser(description=__doc__)
    c.add_argument("output")
    c.add_argument("inputs", nargs="+")
    opt = c.parse_args()
    t = time.process_time()
    summary = join(opt.output, opt.inputs)
    print(json.dumps(dict(**summary, cpu_seconds=round(time.process_time() - t, 4)), indent=2))
