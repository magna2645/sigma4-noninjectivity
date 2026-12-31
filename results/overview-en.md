# Results on the sum of fourth powers of divisors

[Home](../README_en.md) · [日本語](overview-ja.md) · [Paper](../paper/sigma4-en.pdf)

How many inputs can give one value? How common are such inputs? The first question concerns multiplicity, the second concerns density. We write

```math
\sigma_k(n)=\sum_{d\mid n}d^k,\qquad r(n)=\bigl\lvert\lbrace m\ge1:\sigma_4(m)=\sigma_4(n)\rbrace\bigr\rvert.
```

The count includes $n$ itself and places no upper limit on $m$.

## Results with proofs in this repository

| Question | Result | Argument |
|---|---|---|
| How large can a single fiber be? | More than $`2^{93\,098}`$ distinct odd squarefree inputs give one value. | [Weighted counting](../proof/forest.md) |
| How many such values are there? | More than $`2^{700\,127}`$ distinct values even with inputs restricted to products of subsets of the same prime table. | [Theorem 1.1](../paper/sigma4-en.pdf) and [additional counts](../verification/many_values.py) |
| Does knowing some digits help? | Over $2^{100}$ inputs can also share their first and last 14,000 digits, total length and number of divisors. | [Decimal classes](consequences-en.md) |
| How many coprime pairs exist? | More than $`2^{147\,555}`$ unordered pairs. At least one has relative gap less than $`10^{-28\,029}`$. | [Differences and gaps](consequences-en.md) |
| Can we prescribe the gcd? | Yes for any positive integer with at most 400,000 decimal digits. | [Cancellation](consequences-en.md) |
| How about arithmetic progressions? | In every residue class for every modulus at most $`10^{25\,000}`$, infinitely many values have over $2^{1764}$ preimages in that class. | [Chinese remainder theorem](consequences-en.md) |
| What information survives? | For squarefree $n$, the squarefree part of the output determines $\gcd(n,30)$. | [Three signs](recovery-en.md) |
| Does the fraction of inputs with $r(n)=1$ converge? | The natural density $d$ exists and $`0<d<1`$. | [Proof and Lean 4](density-en.md) |
| How frequent are large multiplicities? | The inputs with $`r(n)>2^{93\,098}`$ have positive natural density. Every observed finite pattern of multiplicities also recurs with positive density. | [Recurrence](patterns-en.md) |

A positive limiting proportion may be extremely small. The proof does not make the repeated values easy to observe in a direct search.

**Related questions.** [Two failed divisibility conjectures and an example of a prime quotient](examples-en.md) come with explicit inputs and short checkers. These three examples concern different questions and give no explicit pair with equal fourth-power divisor sums.

## Reports from separate computations

The following estimates come from additional work. **Some of the underlying tables and supporting proofs are outside this release.** The main verification commands and Lean project do not certify these figures. These reports have not undergone external peer review.

### Where is the first repeated input?

In [OEIS A158915](https://oeis.org/A158915), $a(4)$ is the least smaller member of a pair with equal fourth-power sums. The reported range is

```math
10^{17}<a(4)<10^{872\,036}.
```

- **Lower bound.** A separate computation tested uniqueness for inputs up to $10^{17}$ against all positive integers. The estimate $n^4\le\sigma_4(n)\le\zeta(4)n^4$ bounds a partner by less than 1.02 times the cutoff. The calculation also addressed pairs straddling the cutoff.
- **Upper bound.** A separate table of 472,051 primes was used to bound the inputs after cancellation. It gives at least one coprime pair of odd squarefree integers, each of at most 872,036 digits. Increasing the allowance to 875,805 digits gives over $2^{96}$ pairs. Neither calculation identifies an individual pair.

### Density of unique inputs

The separate estimates give $`0.77139<d<1-10^{-872\,037}`$. The lower bound uses the one-sided computation above and some double-precision estimates. See the [outline and limitations](density-en.md). The upper bound uses the short pair and an estimate for the proportion of multipliers avoiding the primes in the separate table. This work leaves $`d>0.90`$ unsettled.

### Perfect powers and consecutive inputs

A computation starting from 10,497,546 primes used different subsets of rows for different questions.

| Constraint | Reported result |
|---|---|
| One square output | More than $`2^{2\,620\,816}`$ odd squarefree inputs map to a single square. This is the case of squarefree part 1 in a calculation prescribing square classes. |
| One cube output | More than $`2^{110\,919}`$ odd squarefree inputs map to a single cube. |
| Eleven consecutive inputs | For every positive $x$ in a certain arithmetic progression, $`r(x+i)>2^{26\,146}`$ simultaneously for $1\le i\le11$. |

The last row gives many partners for each input separately. The eleven outputs need not agree. The [square and cube counts derived from the supplied table](consequences-en.md) count inputs without fixing a common output.

## Open questions for this project

1. Can we write down a single pair? What is the exact value of $a(4)$?
2. Is the multiplicity of $\sigma_4$ unbounded? Any fixed lower bound, however large, leaves this question open.
3. Are $\sigma_8$ and $\sigma_{12}$ injective? We have no proof of non-injectivity for either function. The examples about divisibility across exponents do not settle these questions.
