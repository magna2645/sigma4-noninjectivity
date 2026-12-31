# 非単射性と自然密度の Lean 4 検証記録

[日本語の証明と再現手順](../results/density-ja.md) · [12月29日の非単射性の記録](lean-final.txt) · [記録一覧](README.md)

## 2026年12月31日の再検証

**[全件ビルドと公理検査のログ](lean-density-20261231.txt)**　｜　[日本語論文の第7節](../paper/sigma4-ja.pdf)　｜　[English paper, Section 6](../paper/sigma4-en.pdf)

[公開版](https://github.com/magna2645/sigma4-noninjectivity/tree/952b8aeea1704635b8c4036bc17706c80b2f4693/lean)の Lean 原稿45本と検証スクリプトを使用した。このプロジェクトの以前のビルド結果は使わず、空の出力先で非単射性から自然密度の定理まで再検証した。ログは手元の Linux 環境で実行したものである。

| 結論 | ログで探す定理名（`Sigma4.` 以下） | 依存公理 |
|---|---|---|
| 非単射性 | `not_injective` | 標準の三つとネイティブ評価の二つ |
| 式 (7.1) の逆数和の収束 | `summable_endpoints` | 標準の三つ |
| 一意に決まる割合の極限が存在し、0 < d ≤ 1 | `global_uniqueness_positive_density` と `sigma4_density_explicit` | 標準の三つ |
| 非単射性と組み合わせて 0 < d < 1 | `global_uniqueness_density_between` | 標準の三つとネイティブ評価の二つ |

標準の三つは `propext`、`Classical.choice`、`Quot.sound` である。`native_decide` を使う有限計算には `Lean.ofReduceBool` と `Lean.trustCompiler` が加わる。[公理検査](../lean/DensityAudit.lean)では、逆数和、極限の存在と正値性、その定義を展開した形の三つを調べ、いずれかが標準の三公理以外に依存すると停止する。最後の定理では `#print axioms` で依存公理を表示する。

**検証の範囲**　論文では、命題7.2で原始対の第一成分の個数を評価し、式 (7.1) を導いた。Lean では区間ごとの別の評価から同じ収束を証明した。命題7.2の個数の上界、定理7.1の一般の重複度に関する部分、密度の数値評価、定理1.1の二つの個数の下界はこの形式化の対象に含まれない。

**実行環境と手順**　x86-64 Linux 上で [Lean 4.24.0](https://github.com/leanprover/lean4/releases/tag/v4.24.0) と [Mathlib v4.24.0](https://github.com/leanprover-community/mathlib4/tree/f897ebcf72cd16f89ab4577d0c826cd14afaafc7) を使用した。今回は公式配布物と Mathlib の `lake-manifest.json` に指定された依存先を展開し、Mathlib のキャッシュを取得して `LEAN_PATH` を設定した。通常の Lake 環境での手順は[こちら](../lean/README.md)。

1. 復元した[三つの入力](../data/SHA256SUMS)と[因数表](../data/ROWS.sha256)の SHA-256 を照合した。
2. [reproduce.sh](../lean/reproduce.sh) の `full` で、3,515,085行から二つのバイナリを再生成し、有限計算と最終定理を検証した。二つの[ハッシュ値](lean-inputs.sha256)の一致を確かめ、[Use.lean](../lean/Use.lean) から定理を参照した。
3. [verify-density.sh](../lean/verify-density.sh) に上の出力先を指定し、逆数和の収束、極限の存在、正値性を新しい出力先で検証した。最後に非単射性を使い、上界が厳密になることを検証した。

ログのコマンド行では入力と検査用ファイルの場所を公開版の配置に合わせ、出力の作業ディレクトリは `lean/` からの相対パスで示した。実行時間は環境に依存する。

## 2026年12月30日の検証

正整数 n のうち、約数の四乗和から n が一意に決まるものの割合を考える。n は N 以下で数え、一致する相手はすべての正整数から探す。N を無限に大きくしたときの割合を d とする。

当時の記録によると、Linux x86-64、Lean 4.24.0（`797c613`）、Mathlib v4.24.0 で二段階の検証を行った。

| 範囲 | 実行した検査 | 依存する公理 |
|---|---|---|
| 原始対の端点の逆数和の収束、極限の存在と 0 < d ≤ 1 | [GlobalDensity.lean](../lean/S4Lean/GlobalDensity.lean) までを新しい出力先にコンパイルし、[DensityAudit.lean](../lean/DensityAudit.lean) で命題と公理を照合 | `propext`、`Classical.choice`、`Quot.sound` |
| 一意に決まる割合の上界 d < 1 | 前日の[非単射性の証明](../lean/S4Lean/Final.lean)のビルド結果を再利用し、[StrictDensity.lean](../lean/S4Lean/StrictDensity.lean) をコンパイル | 前記の三つに加え、有限計算の `native_decide` による `Lean.ofReduceBool`、`Lean.trustCompiler` |

以下の4行は当時の検証記録に残る第一段階の出力の抜粋である。12月30日の全工程の生ログは収録していない。第二段階について残るのは実行結果の記述で、12月30日には非単射性の入力データを再生成していない。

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
