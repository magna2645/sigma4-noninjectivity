#!/usr/bin/env bash
# No downloads, git history or search are used here.
set -euo pipefail
cd "$(dirname "$0")"
root="$PWD"
out="$root/work"
d="$out/forest"
mkdir -p "$d"
cxx=(g++ -O3 -std=c++20)
libs=(-lgmpxx -lgmp)
unpack() {
    for f in bases.p64 exponents.e32; do
        xz -dc "data/$f.xz" > "$d/$f.tmp"
        mv "$d/$f.tmp" "$d/$f"
    done
    xz -dc data/selection.groups.1.xz data/selection.groups.2.xz > "$d/selection.groups.tmp"
    mv "$d/selection.groups.tmp" "$d/selection.groups"
    (cd "$d" && sha256sum -c "$root/data/SHA256SUMS")
}
check_rows() {
    (cd "$d" && sha256sum -c "$root/data/ROWS.sha256")
}
restore() {
    unpack
    if [[ -f "$d/factors.rows" ]] && check_rows; then return; fi
    "${cxx[@]}" verification/rows.cpp "${libs[@]}" -o "$out/rows"
    tempdir=$(mktemp -d "$out/rows.XXXXXXXX")
    "$out/rows" 200000000 "$d/bases.p64" "$d/exponents.e32" "$tempdir/factors.rows"
    (cd "$tempdir" && sha256sum -c "$root/data/ROWS.sha256")
    mv "$tempdir/factors.rows" "$d/factors.rows"
    rmdir "$tempdir"
}
verify_cpp() {
    "${cxx[@]}" "$@" verification/recount.cpp "${libs[@]}" -o "$out/recount"
    "$out/recount" "$d/bases.p64" "$d/factors.rows" "$d/selection.groups" | tee "$out/recount.txt"
    grep -Fq 'BOUNDS scale 256 T0 11306606 T 23833107 ' "$out/recount.txt"
    grep -Fxq 'PROVED one value has more than 2^93098 preimages' "$out/recount.txt"
}
case "${1:-full}" in
    smoke)
        python3 -B -S verification/test_forest.py
        python3 -B -S verification/test_variance.py
        "${cxx[@]}" -DUSE_TWELVE verification/recount.cpp "${libs[@]}" -o "$out/test-count"
        python3 -B -S verification/test_recount.py "$out/test-count"
        "${cxx[@]}" lean/S4Lean/pack.cpp "${libs[@]}" -o "$out/test-pack"
        python3 -B -S lean/S4Lean/test_pack.py "$out/test-pack"
        echo 'Small controls passed. Run full to verify the theorem.'
        ;;
    unpack) unpack ;;
    restore) restore ;;
    full) restore; verify_cpp -DUSE_LUCAS ;;
    trial) restore; verify_cpp ;;
    python)
        restore
        python3 -B -S verification/variance.py 200000000 "$d/bases.p64" "$d/exponents.e32" \
            "$d/factors.rows" --groups "$d/selection.groups" | tee "$out/variance.json"
        python3 -B -S - "$out/variance.json" <<'PY'
import json, sys
with open(sys.argv[1]) as file:
    x = json.load(file)["variance"]
if (x["without_variance"], x["T"], x["strict_power"]) != (11306606, 23833107, 93098):
    raise SystemExit("unexpected margins")
print("Both integer margins confirmed.")
PY
        ;;
    *) echo 'usage: bash verify.sh [smoke|unpack|restore|full|trial|python]' >&2; exit 2 ;;
esac
