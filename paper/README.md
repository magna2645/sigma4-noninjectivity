# 約数の四乗和関数の非単射性と整除問題

[日本語 PDF（25ページ）](sigma4-ja.pdf)　｜　[日本語 TeX](sigma4-ja.tex)　｜　[節ごとの案内](../README.md#日本語論文の読み方)　｜　[数列別の解説](../results/oeis-ja.md)

日本語版は1〜2ページで主な結果を述べる。第2〜4節で重複度と値の種類数の下界を証明し、第5〜7節で十進表示、通常の約数和への応用、自然密度を扱う。第8〜9節の数列に関する結果には、主定理とは別の証明と計算を用いる。第10節に検算方法、付録に反例の素因数を収録した。[研究分担と生成AIの利用](../ACKNOWLEDGEMENTS.md)は25ページを参照。

[English PDF (7 pages)](sigma4-en.pdf) · [English TeX](sigma4-en.tex) · [Contributions and use of AI](../ACKNOWLEDGEMENTS.md#contributions-and-use-of-ai) (p. 7)

The English paper covers the main theorem, its proof, coprime pairs, spacing and decimal digits. The expanded Japanese paper also includes natural density, applications to other divisor functions and results on individual OEIS sequences.

## 組版

リポジトリのルートから次を実行する。各版に共通の記法と文献は [layout.tex](layout.tex) と [references.tex](references.tex) にある。

```sh
cd paper
tectonic sigma4-ja.tex
tectonic sigma4-en.tex
```

日本語版は [layout-ja.tex](layout-ja.tex) で article、xeCJK、amsthm、TikZ、fancyhdr を使う。フォントは Noto Serif CJK JP、Noto Sans CJK JP、Noto Sans Mono CJK JP。英語版は amsart を使用。XeLaTeX でも相互参照が確定するまで複数回実行して組版できる。

## 計算の再現

日本語版の第10節、英語版の第6節のコマンドはリポジトリのルートから実行する。[初版の4データファイル](https://github.com/magna2645/sigma4-noninjectivity/tree/e212be009f8a6072a1358c83c54732273df45a6a/data)と、論文を取得した版の検算コードを使う。

[主定理の検算記録](../records/README.md)　｜　[値の種類数の検算](../verification/many_values.py)　｜　[最小共通項](../results/radical/README.md)　｜　[第7項](../results/phi7/README.md)　｜　[素数となる商](../results/ratio/README.md)
