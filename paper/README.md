# On the non-injectivity of the sum of fourth powers of divisors

[日本語 PDF](sigma4-ja.pdf) · [English PDF](sigma4-en.pdf) · [日本語 TeX](sigma4-ja.tex) · [English TeX](sigma4-en.tex)

[研究分担と生成AIの利用](../ACKNOWLEDGEMENTS.md)（日本語版7ページ） · [Contributions and use of AI](../ACKNOWLEDGEMENTS.md#contributions-and-use-of-ai) (English edition, p. 7)

Theorem 1.1 concerns the divisors of one fixed odd squarefree integer. Proposition 2.2 bounds the mean logarithmic multiplicity. Proposition 3.2 bounds the proportion of inputs with any specified output. Section 4 combines these estimates and gives the finite verification. Section 5 treats coprime pairs, spacing and decimal digits.

定理1.1では、ある一つの平方自由な奇数の約数だけを考える。命題2.2で原像の大きさの対数を平均し、命題3.2で一つの値をとる入力の割合を上から抑える。第4節でこの二つの評価と有限計算を組み合わせ、第5節で互いに素な対、入力の間隔、十進表示への帰結を示す。

## Typesetting

Both editions use the AMS article class with [layout.tex](layout.tex) and [references.tex](references.tex). From the repository root, run

```sh
cd paper
tectonic sigma4-ja.tex
tectonic sigma4-en.tex
```

Alternatively, use XeLaTeX with the AMS classes, mathtools, geometry, booktabs, hyperref and xeCJK. Repeat until cross-references have settled. The Japanese edition uses Noto Serif CJK JP, Noto Sans CJK JP and Noto Sans Mono CJK JP.

## Verification

Run the commands in Section 6 from the repository root. The [original data revision](https://github.com/magna2645/sigma4-noninjectivity/tree/e212be009f8a6072a1358c83c54732273df45a6a/data) fixes the four compressed files. Use the programs from the same revision as these PDFs for the additional count of distinct values.

[Verification record](../records/README.md) · [Additional count](../verification/many_values.py)
