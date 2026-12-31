#!/usr/bin/env bash
# From the fixed data files to the Lean 4 theorem.
# Run with "lake env bash reproduce.sh ..." in the project directory.
set -euo pipefail
mode=${1:?use theory, smoke, full DIR, or resume with S4_BUILD}
out=${S4_BUILD:-"$PWD/build-$mode"}
mkdir -p "$out"
out=$(realpath "$out")
obj="$out/objects"
mkdir -p "$obj/S4Lean"
export LEAN_PATH="$obj:$out:${LEAN_PATH:-}"
lean --version | grep -F 'version 4.24.0,'
compile() {
    local name=$1
    echo "Checking $name"
    lean -j2 -o "$obj/S4Lean/$name.olean" "S4Lean/$name.lean"
}
if [[ "$mode" != resume ]]; then
    lean -j2 -o "$obj/S4Lean/Core.olean" -c "$out/Core.c" S4Lean/Core.lean
    if [[ "$mode" != smoke ]]; then
        for name in Arithmetic Sparse Compute Prices Pratt PrimeTable Weights Binomial Budget Mask Forest Selection Checker Packed Audit; do
            compile "$name"
        done
    fi
    if [[ "$mode" = theory ]]; then exit 0; fi
    leanc -O3 -DLEAN_EXPORTING -shared -fPIC "$out/Core.c" -o "$out/libS4Lean_Core.so"
    g++ -O3 -std=c++20 S4Lean/pack.cpp -lgmpxx -lgmp -o "$out/pack"
    g++ -O3 -std=c++20 S4Lean/pratt.cpp -o "$out/pratt"
    if [[ "$mode" = smoke ]]; then
        python3 S4Lean/test_pack.py "$out/pack" "$out/small"
        dir="$out/small"
        cp "$dir/proof.bin" "$out/proof.bin"
    elif [[ "$mode" = full ]]; then
        dir=$(realpath "${2:?directory with bases.p64, factors.rows, selection.groups}")
        "$out/pack" "$dir/bases.p64" "$dir/factors.rows" "$dir/selection.groups" "$out/proof.bin"
    else
        echo 'Unknown mode' >&2
        exit 1
    fi
    "$out/pratt" "$dir/bases.p64" "$out/pratt.bin"
    sha256sum "$out/proof.bin" "$out/pratt.bin"
    python3 S4Lean/encode.py "$out" "$out/Certificate"
    (
        cd "$out"
        for m in Certificate/Block*.lean Certificate/Data.lean; do
            echo "Reading $m"
            lean -j2 -o "${m%.lean}.olean" "$m"
        done
    )
fi
if [[ "$mode" = smoke ]]; then
    lean -j2 --plugin="$out/libS4Lean_Core.so" S4Lean/Smoke.lean
    exit 0
fi
echo 'Checking actual certificate with native_decide'
lean -j2 --plugin="$out/libS4Lean_Core.so" -o "$obj/S4Lean/Accept.olean" S4Lean/Accept.lean
compile Final
compile Progression
compile Density
