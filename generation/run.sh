#!/usr/bin/env bash
# Generate a certificate independently of the distributed forest data.
set -euo pipefail
cd "$(dirname "$0")/.."
export PYTHONPATH="$PWD/verification"
b="$PWD/work/generator"
mkdir -p "$b"
case "$1" in
  control|forest|direct|build) ;;
  *) echo 'usage: bash generation/run.sh control|forest|direct|build' >&2; exit 2 ;;
esac
for prog in choose collect trim centers tally rows; do
    path=generation/$prog.cpp
    if [[ $prog == rows ]]; then path=verification/rows.cpp; fi
    g++ -std=c++20 -O3 -march=native -D_GLIBCXX_ASSERTIONS "$path" -lgmpxx -lgmp -o "$b/$prog"
done
g++ -std=c++20 -O3 -DUSE_LUCAS generation/trial.cpp -lgmpxx -lgmp -o "$b/trial"
case "$1" in
  control)
    g++ -std=c++20 -O3 verification/merge_rows.cpp -o "$b/merge_rows"
    python3 -B -S verification/test_rows.py --bin "$b"
    python3 -B -S generation/test_family.py "$b"
    ;;
  forest)
    python3 -B -S generation/first.py work/regenerated --bin "$b"
    python3 -B -S generation/first.py work/regenerated --check
    g++ -std=c++20 -O3 -DUSE_LUCAS verification/recount.cpp -lgmpxx -lgmp -o "$b/recount"
    d=work/regenerated/final
    "$b/recount" "$d/bases.p64" "$d/factors.rows" "$d/selection.groups"
    ;;
  direct)
    python3 -B -S generation/family.py generation/families/divisor.json work/direct --bin "$b"
    python3 -B -S generation/family.py generation/families/divisor.json work/direct --check
    d=work/direct/final
    "$b/trial" 200000000 "$d/bases.p64" "$d/exponents.e32"
    ;;
esac
