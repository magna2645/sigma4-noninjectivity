# 約数の4乗和関数は単射でない

[研究成果一覧](results/overview-ja.md) · [English](README.md) · [日本語の論文](paper/sigma4-ja.pdf) · [English paper](paper/sigma4-en.pdf) · [Lean 4](lean/README.md)

正整数の約数を、一つ残らず4乗して足す。その和だけで、もとの整数は一意に決まるだろうか。

$$
\sigma_4(n)=\sum_{d\mid n}d^4
$$

答えは**決まらない**。しかも、ある一つの値を取る平方自由な奇数が $2^{93\,098}$ 個を超えることを、計算機を用いて証明した。

それだけ多くの整数があるのに、具体的な二つはまだ特定していない。証明に使うのは「何通り選べるか」と「出力がどれほど偏るか」である。[OEIS A158915](https://oeis.org/A158915) の項 $a(4)$ が存在することが従う。最小値の決定は残る。

## どこまで情報を足せば元の数が分かるか

**先頭と末尾の各14,000桁、総桁数、約数の個数、そして約数の4乗和。** ここまで分かっていても、条件に合う整数が $2^{84}$ 個を超える場合がある。[この結論には、主定理のあと数行の数え上げで届く。](results/consequences-ja.md)

| テーマ | 結果 |
|---|---|
| [互いに素な組と相対差](results/consequences-ja.md) | $2^{147\,555}$ 組を超える。ある一組は相対差 $10^{-28\,025}$ 未満 |
| [出力から分かること](results/recovery-ja.md) | 平方自由な入力なら、2、3、5のどれで割れるかは復元できる |
| [一意に決まる割合](results/density-ja.md) | 全正整数を比較対象にした自然密度 $d$ が存在し、$0<d<1$ |
| [繰り返し現れる並び](results/patterns-ja.md) | 同じ値を取る相手の個数も比も、一度現れた有限の並びは正の割合で繰り返す |
| [関連する三つの具体例](results/examples-ja.md) | OEIS の整除に関する二つの予想への反例と、$\sigma_4(n)/\sigma_2(n)$ が素数になる18桁の例 |

[研究成果一覧](results/overview-ja.md) では、同梱資料で追える結果と、最小の入力の範囲・密度の数値評価・連続する11個の入力など別計算を要する結果を分けた。

[Miwa の原稿](https://hexagonmath.org/pdf/2612.11545v1) も立方体の切断を使って非単射性を証明し、$2^{49\,959}$ 個超という下界を得ている。本稿では別の素数表を使い、森の構造と出力の偏りを利用した。発見の先後は主張しない。

## 最初の一歩

異なる奇素数を掛け合わせた整数 $N$ を一つ作る。$N$ の約数 $n$ はどれも平方自由なので、

$$
\sigma_4(n)=\prod_{p\mid n}(p^4+1)\mid\sigma_4(N).
$$

つまり、$N$ の約数を入力に選ぶと、出力は全部 $\sigma_4(N)$ の約数になる。約数の個数を $\tau$ と書く。もし

$$
\tau(N)>\tau(\sigma_4(N))
$$

なら、鳩の巣原理により重複が生じる。これが[約数の個数だけを使う証明](proof/divisors.md)である。

[日本語の論文](paper/sigma4-ja.pdf)の第2節では、3個の素数から始めて、入力の選び方に制限を加える理由を説明した。こちらの証明では必要な素数を減らし、さらに大きな重複を保証できる。

小さな例だけなら、[examples.py](proof/examples.py) を `python3 proof/examples.py` で試せる。Python の標準ライブラリだけで動く。

## 検算する

64ビットの Linux（x86-64）で、Bash、GNU coreutils、xz、g++（C++20）、GMP 開発用ライブラリを用意する。小規模テストと Python 版では Python 3.11 以降も使用する。このファイルのあるディレクトリで実行する。

```sh
bash verify.sh smoke
bash verify.sh full
```

最初の行は小規模テストである。2行目で全データを復元し、積、選んだ因子の出現箇所、森の条件、整数不等式、底の素数性を検査する。初回は復元に数分以上かかる。計算に必要なデータは同梱されており、探索をやり直す必要はない。終了コードが0で、最後に次の行が出ることを確認する。

```text
PROVED one value has more than 2^93098 preimages
```

`bash verify.sh python` では、復元済みの因数表を使って別実装で検算できる。計算結果と検査範囲は[検証記録](records/README.md)にまとめた。

主定理から導く系の数値と、別問題の具体例だけを確認するには Python の標準ライブラリで足りる。

```sh
python3 results/check.py
python3 results/labos.py
python3 results/prime_ratio.py
```

| 方法 | 素数の個数 | 結論と資料 |
|---|---:|---|
| [森を使った計算機援用証明](proof/forest.md) | 3,515,085 | $2^{93\,098}$ 個を超える重複。入力データと C++・Python の検査器を同梱 |
| [Lean 4 による形式証明](lean/README.md) | 3,515,085 | 同じデータで分散評価を使わず非単射性を証明。有限計算は `native_decide` を使い、Lean のコンパイラを信頼する |
| [約数個数による別証明](proof/divisors.md) | 8,060,573 | $2^{6902}$ 個を超える重複。再生成プログラムと過去の検算記録を収録。この別表は要再生成 |

[論文のソース](paper/README.md) · [データ形式](data/README.md) · [探索と再生成](generation/README.md) · [文献](references/README.md) · [研究分担・AIの利用](ACKNOWLEDGEMENTS.md) · [引用情報](CITATION.cff)
