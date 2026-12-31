# What was checked

The [paper](../paper/sigma4-en.pdf) and [proof](../proof/forest.md) give the mathematics. These records separate the full verification using the supplied data, the full Lean rebuild and the earlier calculation for a different set of primes. Timings are incidental.

[自然密度の検証記録と公理検査](lean-density.md) · [Full Lean 4 rebuild and axiom audit, 31 December](lean-density-20261231.txt) · [Density build instructions](../results/density-en.md)

## Theorem 1.1, revised manuscript of 31 December 2026

The reruns of both main checkers agreed with the original integer results. The Python JSON differed only in CPU time. After running `bash verify.sh full`, run `python3 verification/many_values.py`. This [additional program](../verification/many_values.py) uses the full forest verification. It separately checks the prime labels by a sieve, then counts the degree classes and the isolated rows that introduce an odd prime for the first time among isolated rows. See the [recorded output](many-values.txt). The new count requires distinct exponent vectors to give distinct values, so primality of the labels matters here.

[Propositions 2.2 and 3.2](../paper/sigma4-en.pdf) bound the mean logarithmic multiplicity from below and the mass of a single value from above. The integer comparison $`19\cdot 2^{25}>256(1\,875\,282-93\,098)`$ puts more than $2^{-25}$ of the admissible inputs in fibers larger than $`2^{93\,098}`$. Each value has mass below $`2^{-700\,152}`$, giving more than $`2^{700\,127}`$ such values. The [checks for Section 5](../results/check.py) use exact integer and rational arithmetic.

改訂稿では C++・Python の全件検算を改めて実施した。新しい[追加検算](many-values.txt)では、異なる指数ベクトルが異なる値を与えることを保証するため、全因子の素数性を確認する。さらに次数別の頂点数と、孤立行の中で新しい奇素因子が現れる行の数を調べる。第4節の計算により、固定した $N$ の約数の範囲で、$`2^{93\,098}`$ 個超の原像を持つ値が $`2^{700\,127}`$ 種類を超える。追加検算だけでは定理の検証は完結しない。定理1.1について Lean 4 で検証したのは非単射性である。

## Release checks on 31 December 2026

The C++ and Python implementations both confirmed the integer margins 11,306,606 and 23,833,107. The Python result matches the earlier JSON after excluding CPU time. To distribute the selection table, we split its text into two equal line counts and compressed them separately. We compared the joined text byte for byte with the original and repeated the C++ check from the four distributed files. Both explicit divisibility examples, the prime quotient and the numerical comparisons for the corollaries passed. The separate [Lean rebuild](lean-density-20261231.txt) checked non-injectivity and the existence of a natural density strictly between zero and one for unique inputs. These checks did not repeat the one-sided search up to $10^{17}$ or regenerate the separate large tables in the [research overview](../results/overview-en.md).

2026年12月31日に主定理を C++ と Python で再検算した。行の選択表を前後に分け、結合したデータが元の表とバイト単位で一致することを確認し、配布用の4ファイルからも C++ の全件検査を実行した。関連する三つの具体例と系の整数比較も検算した。別途 [Lean 4 で非単射性と一意に決まる整数の密度定理を再検証](lean-density.md)した。片側10京までの探索と追加報告の大規模な別表の再生成はこの検算に含まれない。

## Main data, checked on 30 December 2026

We decompressed the three inputs and reconstructed all 3,515,085 rows. Their [digest](../data/ROWS.sha256) matched. Both implementations ran on x86-64 Linux with the same reconstructed rows. The test environment used GCC 14.2.0, GMP 6.3.0 and CPython 3.12.16.

| From the repository root | Check | Recorded output |
|---|---|---|
| `bash verify.sh smoke` | Small enumerations, changes that must be rejected, cross-checks of the two counts, packing tests | [smoke.txt](smoke.txt) |
| `bash verify.sh full` | Exact row products, full supports, acyclicity, integer bounds and primality by sieve and Lucas's criterion | [recount.txt](recount.txt) |
| `bash verify.sh python` | Row and exponent audit, deterministic twelve-base test in range, components and independent integer bounds | [variance.json](variance.json) |
| `bash generation/run.sh control` | Small tests of the row and search tools | [generation-control.txt](generation-control.txt) |

The incidence graph has 1,004,374 selected labels, 3,203,024 edges and 1,316,435 components. No component contains more than 128 rows. The label 2 is included below. The entries in the last two columns are subtracted from $256r$.

| Kind | Number of labels | Basic | With variance |
|---|---:|---:|---:|
| Restricted to central counts | 1,004,374 | 336,145,982 | 336,145,982 |
| Binomial test | 734,317 | 518,836,248 | 518,836,248 |
| Other | 15,689 | 33,572,924 | 21,046,423 |
| **Sum** | **1,754,380** | **888,555,154** | **876,028,653** |
| **Margin** | | **11,306,606** | **23,833,107** |

With $`r=3\,515\,085`$, the second margin is greater than $`256\cdot93\,098=23\,833\,088`$. In [the Python output](variance.json), `forest.collision_proved` is false for the preliminary unweighted count alone. Both weighted tests succeed. Use `variance.without_variance` and `variance.T` for the two margins and `variance.collision_proved` for the final conclusion. The optional `bash verify.sh trial` repeats the C++ check with slower primality testing by trial division.

## Lean 4

On **31 December 2026** we rebuilt the proof from the distributed inputs, checked both binary digests, imported the final results and ran the two stages of the density verification. See the [build log](lean-density-20261231.txt) and [proof guide](../results/density-en.md). The first stage uses only `propext`, `Classical.choice` and `Quot.sound`. The strict upper bound also uses `Lean.ofReduceBool` and `Lean.trustCompiler` through the finite certificate.

[The recorded final build](lean-final.txt) ran on **29 December 2026**. It established `Sigma4.not_injective` using `native_decide`. [The Lean instructions](../lean/README.md) give the trust assumptions and commands. On 30 December the [matrix](pack.txt) and [primality](pratt.txt) binaries were regenerated from the main data, with lengths 699,079,460 and 278,667,848 bytes. Both [digests](lean-inputs.sha256) agreed with the earlier run. The 42 matrix chunks and 17 primality chunks were checked by decoding them back to the original bytes. Lean itself was not rerun in this packaging step.

## Divisor-count proof

The [C++ product test](direct.txt) and [FLINT calculation](direct-flint.json) are earlier records for the 8,060,573-prime example. Their input hashes are in [divisor.json](../generation/families/divisor.json). Only the small generation controls were rerun for this route. The larger table requires [regeneration](../generation/README.md).

## 検算の範囲

2026年12月30日の配布準備では、351万5,085行すべてを復元し、C++ と Python の両方で検算した。Python の `forest.collision_proved` は重みを付ける前の評価に対応する。この段階の評価だけでは足りない。重みを付けると、分散評価を使わなくても差は 11,306,606 で正になり、使うと 23,833,107 になる。

12月29日の非単射性の記録、30日の公理検査の抜粋、31日の全件再検証ログを[日付別に掲載した](lean-density.md)。806万573個の素数による別証明には過去の検算記録を載せた。この別表は同梱していない。
