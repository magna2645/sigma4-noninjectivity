# A Lean 4 proof of non-injectivity

[Final theorem](S4Lean/Final.lean) · [Import examples](Use.lean) · [Previous Lean output](../records/lean-final.txt) · [Paper](../paper/sigma4-en.pdf)

The following statement uses the positive naturals as its domain. The sum in the conclusion is Mathlib's sum over the divisors of the input.

```lean
theorem not_injective :
    ¬ Function.Injective (fun n : {n : ℕ // 0 < n} => ∑ d ∈ n.val.divisors, d ^ 4) :=
  Packed.noninj_of_check Certificate.matrix Certificate.primes accepted
```

`Sigma4.exists_collision` gives the existential version. [Progression](S4Lean/Progression.lean) and [Density](S4Lean/Density.lean) also provide a consequence for the count of integers with a globally unique image. The formal proof uses the positive **basic** margin. The bound of more than $`2^{93\,098}`$ preimages comes from the separate integer computation and the variance estimate in the paper.

## Density theorem

[自然密度の検証記録と依存公理](../records/lean-density.md) · [Audit script](verify-density.sh)

[GlobalDensity](S4Lean/GlobalDensity.lean) proves convergence and a positive limit for the proportion of inputs unique among all positive integers. [StrictDensity](S4Lean/StrictDensity.lean) uses non-injectivity to make the upper bound strict. See the [proof guide and build commands](../results/density-en.md) and [日本語の手順](../results/density-ja.md). The numerical density estimates in the research overview are separate.

## What is trusted

[Core](S4Lean/Core.lean) implements the checker. [Packed](S4Lean/Packed.lean) proves an implication from acceptance of the input to the mathematical conclusion. [Audit](S4Lean/Audit.lean) reports theorem dependencies. [Accept](S4Lean/Accept.lean) uses `native_decide` on the actual certificate, which requires trust in native evaluation and the Lean compiler. In the recorded run, `#print axioms Sigma4.not_injective` lists `propext`, `Classical.choice`, `Lean.ofReduceBool`, `Lean.trustCompiler` and `Quot.sound`. The C++ and Python converters supply data. Their digests identify the files for comparison. The theorem checks the content itself.

## Reproduction

The recorded build used x86-64 Linux, Lean 4.24.0 with its matching Lake and C compiler support, Git, Mathlib v4.24.0, g++ with C++20 support, GMP development libraries, Bash, GNU coreutils, xz and Python 3 with NumPy. The first setup fetches Lean dependencies. Allow several GiB for the generated proof alone, in addition to the Lean toolchain and Mathlib. Start at the repository root, using fresh build directories.

```sh
bash verify.sh restore
cd lean
lake update
lake exe cache get
lake env bash reproduce.sh theory
lake env bash reproduce.sh smoke
lake env bash reproduce.sh full ../work/forest
lake env bash -c 'LEAN_PATH="$PWD/build-full/objects:$PWD/build-full:$LEAN_PATH" lean -j2 Use.lean'
```

- `theory` checks the conditional theorem and the audit without the large input.
- `smoke` checks a small encoding through Lean. Passing this stage alone does not establish the theorem.
- `full` builds the mathematical modules and converters, generates the data modules, evaluates the full certificate, and builds the final theorems. The last command imports the results and inspects the axioms.
- For a repeat in a fresh directory, set `S4_BUILD` to a new output path and adjust the final import paths accordingly. The encoders intentionally refuse to overwrite existing data.

The two binary files generated under `build-full/` should match [these SHA-256 values](../records/lean-inputs.sha256). To compare after the build, from `lean/` run

```sh
(cd build-full && sha256sum -c ../../records/lean-inputs.sha256)
```

To check the full density theorem, run the following from `lean/` after the `full` build.

```sh
lake env bash verify-density.sh "$PWD/build-full"
```

Without the argument, the script checks summability, existence and positivity without reading any large certificate. See the [combined build log](../records/lean-density-20261231.txt) and [axiom audit](../records/lean-density.md).

## 日本語

`Sigma4.not_injective` は正整数上の非単射性を述べる。検証に合格すれば非単射になるという定理を証明し、実際の入力に対する判定を `native_decide` で行う。従って Lean のコンパイラを信頼する。上記 `full` が本番の検査である。分散評価を使う $`2^{93\,098}`$ 個超という下限は[論文](../paper/sigma4-ja.pdf)と整数計算で扱う。2026年12月31日に両入力を再生成し、非単射性と一意に決まる割合の自然密度を[再検証](../records/lean-density.md)した。
