#!/usr/bin/env python3
"""Check the binary layout independently on small, non-collision fixtures.

Run with python3 test_pack.py ./pack. Optionally pass a nonexisting directory
as a second argument to keep the first fixture for a Lean smoke test.
"""
from math import comb, prod
from pathlib import Path
import struct
import subprocess
import sys
import tempfile

# Composite factor labels are allowed. Their product is what matters.
ROWS = {
    3: [41], 5: [313], 19: [17, 3833], 43: [17, 100553],
    331: [17, 41, 8610913], 631: [17, 313, 14896841],
    733: [17, 17, 499445449], 1063: [17, 41, 915946873],
}
FIRST = [3, 5, 19, 43, 331, 631]
GROUPS = "17 2 3 4 5\n41 0 4\n"


def run(exe, root, bases, groups, error=None, wrong=False):
    root.mkdir()
    bp, fp, gp, out = [root / s for s in
                       ("bases.p64", "factors.rows", "selection.groups", "proof.bin")]
    bp.write_bytes(b"".join(struct.pack("<Q", p) for p in bases))
    with fp.open("wb") as file:
        for p in bases:
            a = ROWS[p].copy()
            a[-1] |= 1 << 31
            if wrong:
                a[0] ^= 2
            file.write(struct.pack(f"<{len(a)}I", *a))
    gp.write_text(groups, encoding="ascii")
    command = [exe, bp, fp, gp, out]
    res = subprocess.run(command, capture_output=True, text=True)
    if error:
        assert res.returncode != 0 and error in res.stderr and not out.exists(), res
        return
    assert res.returncode == 0, res
    data = out.read_bytes()
    assert subprocess.run(command, capture_output=True).returncode != 0
    assert out.read_bytes() == data
    w = struct.unpack(f"<{len(data)//4}I", data)
    n, r, g, u = w[:4]
    assert n == len(bases) and g == len(groups.splitlines())
    rows = [w[i:i+6] for i in range(4, 4+6*n, 6)]
    top = 4 + 6*n + r
    roots = w[top-r:top]
    cols = [w[i:i+5] for i in range(top, top+5*(g+u), 5)]
    assert cols[g][0:2] == (2,n) and cols[g][3] == 0
    assert n == r + sum(c[1]-1 for c in cols[:g])
    assert [c[0] for c in cols[:g]] == [int(s.split()[0]) for s in groups.splitlines()]
    pos = top + 5*(g+u)
    for i, (depth, color, incoming, child, width, off) in enumerate(rows):
        assert off == pos
        pos += 2*width
        if incoming < r:
            assert roots[incoming] == color == i and child == depth == 0
        else:
            j = incoming-r
            assert j < g and 1 <= child < cols[j][1]
            idx = cols[j][4]
            assert w[idx+2*child] == i
            par = rows[w[idx]]
            assert par[0]+1 == depth and par[1] == color
        factors = []
        for k in range(width):
            j, slot = w[off+2*k:off+2*k+2]
            assert 0 <= j < len(cols) and 0 <= slot < cols[j][1]
            factors.append(cols[j][0])
            rev = cols[j][4] + 2*slot
            assert w[rev:rev+2] == (i,k)
        assert sorted(factors) == sorted([2] + ROWS[bases[i]])
        assert prod(factors) == bases[i]**4 + 1
    for j, (q,d,c,mode,off) in enumerate(cols):
        assert pos == off
        pos += 2*d
        indices = w[off:pos:2]
        colors = [rows[i][1] for i in indices]
        if j < g:
            assert mode == 2 and len(set(colors)) == 1
            assert c == 256*d + 1 - (comb(d,d//2)**256).bit_length()
        elif q != 2 and 2 <= d <= 192 and len(set(colors)) == d:
            assert mode == 1 and colors == sorted(colors)
            numer = sum(b * ((b**256).bit_length()-1)
                        for b in (comb(d,k) for k in range(d+1)))
            assert c == 256*d - (numer >> d)
        else:
            assert mode == 0 and c == ((d+1)**256-1).bit_length()
    assert pos == len(w)
    gap = 256*n - sum(col[2] for col in cols)
    assert gap <= 0 and f"T0 {gap} " in res.stdout
    if bases == FIRST:
        # Parent of 17 was not its first row. Column 313 requires a color sort.
        assert roots == (0,1) and w[cols[0][4]] == 4
        rev = next(c[4] for c in cols if c[0] == 313)
        assert w[rev:rev+4:2] == (5,1)
    print(res.stdout, end="")


def main():
    if not __debug__:
        raise RuntimeError("requires assertions")
    exe = Path(sys.argv[1]).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        t = Path(tmp)
        run(exe, Path(sys.argv[2]) if len(sys.argv) > 2 else t/"mixed", FIRST, GROUPS)
        run(exe, t/"repeat", [3,331,733], "41 0 1\n")
        run(exe, t/"alone", [3], "")
        run(exe, t/"cycle", [331,1063], "17 0 1\n41 0 1\n", "cycle")
        run(exe, t/"partial", FIRST, "17 2 3 4\n", "incomplete")
        run(exe, t/"duplicate", [3,3], "", "base order")
        run(exe, t/"wrong", [3], "", "product", wrong=True)
    print("pack fixtures passed")


if __name__ == "__main__":
    main()
