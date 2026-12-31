#!/usr/bin/env bash
# Run under lake env from this project directory.
set -euo pipefail
lean --version | grep -F 'version 4.24.0,'
out=$(mktemp -d "$PWD/build-positive.XXXXXXXX")
echo "New build directory $out"
mkdir -p "$out/S4Lean"
export LEAN_PATH="$out:${LEAN_PATH:-}"
compile() {
    local m=$1
    echo "Checking $m"
    lean -j2 -DwarningAsError=true -o "$out/S4Lean/$m.olean" "S4Lean/$m.lean"
}
batch() {
    local n p rc=0
    local -a jobs=()
    for n in "$@"; do
        compile "$n" &
        jobs+=("$!")
    done
    for p in "${jobs[@]}"; do
        wait "$p" || rc=1
    done
    return "$rc"
}
compile Arithmetic
compile Progression
compile Basic
batch Primitive Roots Tau Mass
batch Peel NatPeriodic Plan RootSums
batch Interactions Shells Natural Spacing
batch Concentrate Moment Fibers Typical
batch Block Parameters
compile EndpointBound
compile GlobalDensity
lean -j2 -DwarningAsError=true DensityAudit.lean
echo 'Global density theorem and axiom audit passed.'
# Optional: combine with the earlier full certificate after its own build.
if [[ $# -gt 0 ]]; then
    full=$(realpath "$1")
    test -f "$full/objects/S4Lean/Density.olean"
    for m in Core Sparse Compute Prices Pratt PrimeTable Weights Binomial \
             Budget Mask Forest Selection Checker Packed Accept Final Density; do
        file="$full/objects/S4Lean/$m.olean"
        test -f "$file"
        ln -s "$file" "$out/S4Lean/$m.olean"
    done
    export LEAN_PATH="$out:$full:$LEAN_PATH"
    compile StrictDensity
    echo 'Strict upper bound passed with the separate certificate.'
fi
