#!/usr/bin/env python3
"""Regression and negative cases for recount.cpp."""

import json
import re
import subprocess
import sys
from pathlib import Path
from tempfile import TemporaryDirectory
from types import SimpleNamespace

from plain import need

from test_rows import B, build, table
from variance import verify


def test(binary):
    data, labels = build()
    p, e, rows = table(data, labels)
    powers = p.tobytes()
    terms = rows.tobytes()
    valid = b"241 20 30 32 37\n313 1 51\n401 22 34 37\n521 9 36 49\n2153 34 36\n"
    passed = failed = 0
    with TemporaryDirectory() as work:
        d = Path(work)
        (d / "e").write_bytes(e.tobytes())

        def case(x=powers, y=terms, g=valid, ok=False, control=True):
            nonlocal failed, passed
            for f, v in [("p", x), ("rows", y), ("g", g)]:
                (d / f).write_bytes(v)
            done = subprocess.run(
                [str(binary), "p", "rows", "g"] + (["--control"] if control else []),
                cwd=d,
                capture_output=True,
                timeout=30,
                text=True,
            )
            if not ok:
                need(
                    done.returncode == 1 and done.stderr.startswith("ERROR "),
                    "invalid input accepted",
                )
                failed += 1
                return
            need(
                done.returncode == 0 and done.stdout.endswith("INCONCLUSIVE\n"),
                "trial " + done.stderr,
            )
            ref = verify(
                SimpleNamespace(
                    B=B,
                    p64=d / "p",
                    e32=d / "e",
                    rows=d / "rows",
                    groups=d / "g",
                    flint=False,
                    limit=192,
                    scale=256,
                )
            )["variance"]
            m = re.search(r"T0 (-?\d+) T (-?\d+)", done.stdout)
            need(
                m and list(map(int, m.groups())) == [ref["without_variance"], ref["T"]], "charges"
            )
            passed += 1

        case(ok=True)
        case(g=b"313 1 51", ok=True)
        case(g=b"857 35 42\n", ok=True)
        case(control=False)
        for bad in [
            b"",
            b"\n",
            valid + valid,
            b"313 1 50",
            b"313 1 51 51",
            b"313 51 1",
            b"313 1",
            b"401 22 34",
            b"857 35 42\n8209 35 42",
            b"1 1 2",
            b"313 1 51x",
            b"313 1 51\n\n",
            b"313 -1 51",
            b"313 1 4294967296",
            b"313 1 51\x00",
        ]:
            case(g=bad)
        for bad in [b"", powers[:-1], powers[:-8], powers[:-8] + powers[:8], powers + b"x"]:
            case(x=bad)
        for bad in [
            b"",
            terms[:-1],
            terms[:-4],
            terms + terms[:4],
            terms + b"x",
            b"\x00" * 4 + terms[4:],
        ]:
            case(y=bad)
        # 9 fits the strict order and its row has the exact required product.
        # Only the primality test should reject this case.
        bad = data.copy()
        bad[2] = (9, [(9**4 + 1) // 2])
        x, _, y = table(bad, labels)
        case(x=x.tobytes(), y=y.tobytes())
    return dict(positive_controls=passed, rejections=failed)


if __name__ == "__main__":
    print(json.dumps(test(Path(sys.argv[1]).resolve())))
