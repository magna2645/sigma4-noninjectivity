# The sum of fourth powers of divisors is not injective

[日本語](README.md) · [研究成果一覧](results/overview-ja.md) · [Results in English](results/overview-en.md) · [Paper in English](paper/sigma4-en.pdf) · [日本語の論文](paper/sigma4-ja.pdf) · [Proof](proof/forest.md) · [Lean 4](lean/README.md)

**Can you recover a positive integer from the sum of the fourth powers of all its positive divisors?** Even if the input is odd and squarefree, the answer is no.

**How often is recovery possible?** The proportion of inputs uniquely determined among all positive integers tends to a limit strictly between zero and one. Section 6 of the [English paper](paper/sigma4-en.pdf) proves the density theorem, including the convergence of the reciprocal sum. The [Lean 4 build log](records/lean-density-20261231.txt) covers both non-injectivity and the density of unique inputs. The [Japanese paper](paper/sigma4-ja.pdf) also treats [related OEIS questions](results/oeis-ja.md), including the seventh term of A015762.

```math
\sigma_4(n)=\sum_{d\mid n}d^4,\qquad
\exists\,a,b\in\mathbb Z_{>0},\quad a<b,\quad \sigma_4(a)=\sigma_4(b).
```

**Use of AI.** The author, magna, used **GPT-6.3 Astra** in **Persistent mode** to find the proof that σ₄ is not injective. Generative AI also assisted with computations, verification code, formalization in Lean 4 and writing the paper. [Contributions and scope of verification](ACKNOWLEDGEMENTS.md#contributions-and-use-of-ai)

[Theorem 1.1](paper/sigma4-en.pdf) gives a quantitative result. Among the divisors of a single odd squarefree integer $N$, **more than $`2^{700\,127}`$ distinct values each have more than $`2^{93\,098}`$ preimages.**

```math
R_N(m)=\bigl\lvert\lbrace n\mid N:\ \sigma_4(n)=m\rbrace\bigr\rvert,
```

```math
\bigl\lvert\lbrace m\ge1:R_N(m)>2^{93\,098}\rbrace\bigr\rvert>2^{700\,127}.
```

The proof counts possibilities. It does not exhibit a pair or determine the smallest input in [OEIS A158915](https://oeis.org/A158915).

To see the small examples before running the full check, try [examples.py](proof/examples.py) with `python3 proof/examples.py`. It uses only the Python standard library.

## How much extra information would identify the input?

**Even the first and last 14,000 decimal digits, the total length, the divisor count and the sum of fourth powers together can leave more than $2^{100}$ possibilities.** The [short counting proof](results/consequences-en.md) starts from the theorem above.

| Topic | Result |
|---|---|
| [Coprime pairs](results/consequences-en.md) | Over $`2^{147\,555}`$ pairs, including a pair with relative gap below $`10^{-28\,029}`$. |
| [Information preserved](results/recovery-en.md) | For squarefree inputs the output determines divisibility by 2, 3 and 5. |
| [Globally unique inputs](results/density-en.md) | Their natural density $d$ exists and $`0<d<1`$. |
| [Patterns](results/patterns-en.md) | Every observed finite pattern of multiplicities and ratios occurs with positive density. |
| [Three explicit examples](results/examples-en.md) | Counterexamples to two divisibility conjectures in OEIS and an 18-digit input with prime $`\sigma_4(n)/\sigma_2(n)`$. |

The [results overview](results/overview-en.md) separates the included proofs from reports on the least input, numerical density bounds and eleven consecutive inputs, which use additional computations.

[Miwa's paper](https://hexagonmath.org/pdf/2612.11545v1) also establishes non-injectivity, using cube sections to obtain more than $`2^{49\,959}`$ preimages. Here we use a different set of primes, a forest of overlapping supports and the distribution of factor counts. We make no priority claim.

## Verify the main result

Start in the directory containing this README. The recorded environment was x86-64 Linux. Use little-endian 64-bit Linux (eight-byte `unsigned long`) with Bash, GNU coreutils, xz, a C++20 compiler (`g++`) and the GMP development headers and libraries. Use Python 3.11 or newer for the controls, the additional count and the second implementation. The first full run reconstructs the factors locally and can take several minutes. No account, remote data or search is needed.

```sh
bash verify.sh smoke
bash verify.sh full
python3 verification/many_values.py
```

The first command runs small controls. The second proves the bound on a single multiplicity. It should end with

```text
PROVED one value has more than 2^93098 preimages
```

The last command uses the full check and verifies the additional counts and inequalities for the $`2^{700\,127}`$ bound on the number of distinct values. All three commands should exit with status zero.

The [verification record](records/README.md) explains the intermediate integers. For a second calculation, run `bash verify.sh python`. The two implementations share the data and the row reconstruction. They check the row identities and count the allowed choices separately.

The following smaller checks use only Python's standard library. They verify supporting counts and the explicit examples independently of the main multiplicity check.

```sh
python3 results/check.py
python3 results/labos.py
python3 results/prime_ratio.py
```

## How the proof works

Take a product $N$ of distinct odd primes. For each divisor $n$ of $N$,

```math
\sigma_4(n)=\prod_{p\mid n}(p^4+1)\mid\sigma_4(N).
```

If $N$ has more divisors than $\sigma_4(N)$, two inputs must give the same output. [A separate proof](proof/divisors.md) does precisely this. The main proof uses fewer primes. It restricts which subsets can be chosen and weights the factor counts by how often they occur. This gives two different bounds from one table.

| Method | Primes | What is verified | Material supplied |
|---|---:|---|---|
| [Weighted counting on a forest](proof/forest.md) | 3,515,085 | Non-injectivity and the multiplicity bound | Complete compressed data, C++ and Python |
| [Lean 4](lean/README.md) | 3,515,085 | Non-injectivity using the bound without the variance estimate | Same input, formal proof and build instructions |
| [Counting divisors](proof/divisors.md) | 8,060,573 | More than $2^{6902}$ preimages in a separate computation | Generator, checkers and earlier results. The second table must be regenerated |

The [Lean theorem](lean/S4Lean/Final.lean) uses `native_decide` for the large finite calculation and trusts the Lean compiler. The formal statement covers existence. The numerical multiplicity bound is proved in [Sections 2–4 of the paper](paper/sigma4-en.pdf).

[Paper sources](paper/README.md) · [Data format](data/README.md) · [Regeneration](generation/README.md) · [References](references/README.md) · [Contributions and AI use](ACKNOWLEDGEMENTS.md#contributions-and-use-of-ai) · [Citation](CITATION.cff)
