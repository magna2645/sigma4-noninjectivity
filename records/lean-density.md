# 自然密度の Lean 4 検証記録

[日本語の証明と再現手順](../results/density-ja.md) · [非単射性の実行記録](lean-final.txt) · [記録一覧](README.md)

## 2026年12月30日の検証

正整数 n のうち、約数の四乗和から n が一意に決まるものの割合を考える。n は N 以下で数え、一致する相手はすべての正整数から探す。N を無限に大きくしたときの割合を d とする。

当時の記録によると、Linux x86-64、Lean 4.24.0（`797c613`）、Mathlib v4.24.0 で二段階の検証を行った。

| 範囲 | 実行した検査 | 依存する公理 |
|---|---|---|
| 原始対の端点の逆数和の収束、極限の存在と 0 < d ≤ 1 | [GlobalDensity.lean](../lean/S4Lean/GlobalDensity.lean) までを新しい出力先にコンパイルし、[DensityAudit.lean](../lean/DensityAudit.lean) で命題と公理を照合 | `propext`、`Classical.choice`、`Quot.sound` |
| 一意に決まる割合の上界 d < 1 | 前日の[非単射性の証明](../lean/S4Lean/Final.lean)のビルド結果を再利用し、[StrictDensity.lean](../lean/S4Lean/StrictDensity.lean) をコンパイル | 前記の三つに加え、有限計算の `native_decide` による `Lean.ofReduceBool`、`Lean.trustCompiler` |

以下の4行は当時の検証記録に残る第一段階の出力の抜粋である。全工程の生ログは収録していない。第二段階について残るのは実行結果の記述で、12月30日には非単射性の入力データを再生成していない。

```text
Sigma4.summable_endpoints: [propext, Quot.sound, Classical.choice]
Sigma4.global_uniqueness_positive_density: [propext, Classical.choice, Quot.sound]
Sigma4.sigma4_density_explicit: [propext, Classical.choice, Quot.sound]
Global density theorem and axiom audit passed.
```

[公開版の照合対象](https://github.com/magna2645/sigma4-noninjectivity/tree/fc47cfe045e5e5bea73465c926afc603b12159bb/lean)と検証時点の原稿を比較した。S4Lean 内の43本と直下の2本を合わせた全45本の Lean 原稿、`lean-toolchain` はそれぞれバイト単位で一致した。`verify-density.sh` の差は冒頭のコメント、`lakefile.toml` の差はプロジェクト自身の版番号だけである。

第一段階の公理検査は、三つの定理のいずれかに許可した三公理以外の依存があれば失敗する。第二段階の公理は Lean の `#print axioms` で表示する。密度 d の数値評価や、一般の重複度ごとの密度はこの検査の対象に含まれない。

## 再検証

第一段階はリポジトリのルートから次の手順で実行できる。素数表も C++ の検算器も使用しない。

```sh
cd lean
lake update
lake exe cache get
lake env bash verify-density.sh
```

第二段階まで確認するには、[非単射性の全件版](../lean/README.md)をビルドしたうえで、同じ lean ディレクトリで次を実行する。

```sh
lake env bash verify-density.sh "$PWD/build-full"
```


[GitHub Actions の実行履歴](https://github.com/magna2645/sigma4-noninjectivity/actions/workflows/lean-density.yml)では、第一段階の検査の状況を確認できる。[自動検証の設定](../.github/workflows/lean-density.yml)は Lean 原稿や検査手順の変更時、または手動実行時にこの検査を行う。厳密な上界 d < 1 に必要な第二段階は含まれない。
