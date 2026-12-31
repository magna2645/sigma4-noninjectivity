# How often does the fourth-power divisor sum determine its input?

[Overview](../README_en.md) · [日本語](density-ja.md) · [English paper, Section 6](../paper/sigma4-en.pdf) · [Lean build log](../records/lean-density-20261231.txt)

Two different positive integers can have the same sum of fourth powers of their divisors. How common are inputs that have such a partner?

Section 6 of the paper proves convergence using a bound for the number of first entries of primitive pairs. The formal proof below bounds a reciprocal sum on each interval directly. The quantitative counting bound in Proposition 6.2 and the claims for general multiplicities are outside the formalization.

Write $`F(n)=\sigma_4(n)=\sum_{e\mid n}e^4`$. Call a positive integer $n$ **unique** if it is the only positive integer with value $F(n)$. Put

```math
U(N)=\bigl\lvert\lbrace 1\le n\le N:\ \forall m\ge1,\ F(m)=F(n)\Rightarrow m=n\rbrace\bigr\rvert.
```

The possible partner $m$ can exceed $N$.

**Theorem.** The limit $d=\lim_{N\to\infty}U(N)/N$ exists and satisfies $`0<d<1`$. Thus the unique inputs and the inputs with partners both have positive natural density.

The [Lean 4 proof](../lean/S4Lean/StrictDensity.lean) establishes this qualitative result. The final section describes a separate numerical analysis.

## Why a single collision gives $`d<1`$

Suppose $a\ne b$ and $F(a)=F(b)$. Take $k=1+abj$ for any $j=0,1,\ldots$. Then $\gcd(k,ab)=1$, so multiplicativity gives

```math
F(ak)=F(a)F(k)=F(b)F(k)=F(bk).
```

Every term in the arithmetic progression $a,a+a^2b,a+2a^2b,\ldots$ has a partner. The progression alone has density $1/(a^2b)$, so once the limit exists, $`d\le1-1/(a^2b)<1`$. The [counting argument](../lean/S4Lean/Progression.lean) needs only the existence of one collision.

## Existence and positivity

Given a collision, remove each prime power that occurs with the same positive exponent on both sides. For instance, if a prime occurs with exponents 2 and 3, keep both powers in full. The resulting **primitive pair** $(a,b)$ may still have a common prime divisor.

By the [primitive decomposition](../lean/S4Lean/Primitive.lean), an input $n$ has a partner precisely when $n=ak$ for some primitive pair $(a,b)$ and some positive integer $k$ with $\gcd(k,ab)=1$.

Let $E$ be the set of integers that occur on either side of a primitive pair. Each integer appears in this set just once, regardless of how many partners it has. The central estimate is

```math
\sum_{a\in E}\frac1a<\infty.
```

To see why this suffices, first assume the estimate.

1. **Existence.** Restrict to $a\le Y$. The inequalities $`x^4\le F(x)<2x^4`$ give $`b<2a`$, so only finitely many pairs remain. Each pair defines a periodic condition of period $a^2b$. Their union has a density. For every $N$, the fraction of inputs missed by this restriction is at most $`\sum_{a\in E,\ a>Y}1/a`$, since each missed input is a multiple of some such $a$. This uniform error tends to zero, proving existence of the original limit.
2. **Positivity.** Choose $Y$ so that this tail is less than $1/2$. The integers coprime to $Y!$ have density $`c=\varphi(Y!)/Y!>0`$. None of them is divisible by any $`1<a\le Y`$, and $1\notin E$.
3. Now choose $Z\ge Y$ with tail less than $c/4$. Take $N$ divisible by $Z!Y!$. If $`Y<a\le Z`$ divides an integer $n$ coprime to $Y!$, then $n/a$ is also coprime to $Y!$. As $N/a$ is a multiple of $Y!$, there are at most $cN/a$ such $n$ up to $N$. Summing over these $a$ in $E$ costs less than $cN/2$. The remaining $`a>Z`$ cost less than $cN/4$. Hence $U(N)/N\ge c/4$ along this subsequence. The limit already exists, so it is positive.

[Periodic sets](../lean/S4Lean/NatPeriodic.lean) · [Limit and positivity](../lean/S4Lean/Natural.lean)

## Why the reciprocal sum converges

The following outline gives a route through the [formal proof](../lean/S4Lean/GlobalDensity.lean).

- Write $p\parallel n$ if $p\mid n$ and $p^2\nmid n$. Removing these primes leaves a factor $s(n)$ with $F(n)=F(s(n))\prod_{p\parallel n}(p^4+1)$. First [bound the contribution](../lean/S4Lean/Typical.lean) of inputs with many divisors or large $s(n)$, along with inputs for which some $p^4+1$ has many small divisors. This bounds the divisor count of the common output for the remaining inputs. It also controls the [effect of exceptional partners](../lean/S4Lean/Fibers.lean) on the original count.
- Outside the exceptional cases, a sufficiently large primitive pair has primes $p\parallel a$ and $q\parallel b$ for which $p^4+1$ and $q^4+1$ share a large divisor. An [average bound on products of gcds](../lean/S4Lean/Moment.lean), applied in both directions, [bounds the cofactors](../lean/S4Lean/Concentrate.lean). For a parameter $C\ge2$ chosen for each interval, one gets $`p>C^{10}`$ and $(p^4+1)/(q^4+1)=u/v$ with $1\le u,v\le C$. Primitivity gives $p\ne q$.
- For fixed $u,v$, any two distinct candidates $`p<r`$ satisfy $2p\le r$. The [spacing argument](../lean/S4Lean/Spacing.lean) compares $(rq)^4$ and $(ps)^4$ for two solutions $(p,q),(r,s)$ using the gap between distinct fourth powers. The reciprocal sum of the candidate primes is at most $2/C^{10}$ per ratio and at most $2/C^8$ in total.
- The [interval estimate](../lean/S4Lean/EndpointBound.lean) and the [choice of parameters](../lean/S4Lean/Parameters.lean) give a polynomial $P$ such that for every sufficiently large $j$,

```math
\sum_{a\in E,\;2^{P(j)} \lt a \le 2^{P(j+1)}}\frac{1}{a}\le\frac{10}{2^j}.
```

The upper bounds [sum to a finite number](../lean/S4Lean/Shells.lean), proving the desired convergence.

## Checking the result in Lean 4

Use Lean 4.24.0 and Mathlib v4.24.0. See the [Lean setup](../lean/README.md) for prerequisites. Start at the repository root.

~~~sh
cd lean
lake update
lake exe cache get
lake env bash verify-density.sh
~~~

This checks convergence and $`0<d\le1`$ independently of the finite collision certificate. [DensityAudit.lean](../lean/DensityAudit.lean) checks the theorem with its counting condition and divisor sums written out. It rejects dependencies outside Lean's three standard axioms for the three declarations it inspects.

To check $`d<1`$ as well, start at the repository root after the setup above.

~~~sh
bash verify.sh restore
cd lean
lake env bash reproduce.sh full ../work/forest
lake env bash verify-density.sh "$PWD/build-full"
~~~

If the full certificate has already been built from these data, run just the last command in the lean directory. Adjust the argument if the full build used a different output directory.

| Theorem in namespace Sigma4 | Conclusion | Dependencies |
|---|---|---|
| [summable_endpoints](../lean/S4Lean/GlobalDensity.lean) | The reciprocal sum over primitive endpoints converges | Three standard axioms |
| [sigma4_density_explicit](../lean/S4Lean/GlobalDensity.lean) | Existence of the limit and $`0<d\le1`$ | Three standard axioms |
| [global_uniqueness_density_between](../lean/S4Lean/StrictDensity.lean) | $`0<d<1`$ | Also uses native evaluation of the finite certificate |

The three standard axioms are `propext`, `Classical.choice` and `Quot.sound`. The last theorem also uses `Lean.ofReduceBool` and `Lean.trustCompiler` through `native_decide`. The script prints the dependencies of the last theorem as well.

## A separate numerical lower bound

A computer-assisted analysis gives **$`d>0.77139`$**. This is a lower bound for the limiting proportion. The exact limit and the proportion in any given finite interval remain separate questions.

The analysis relies on an earlier computation establishing global uniqueness for every input up to $10^{17}$. Outside an exceptional set $B$, two inputs with equal outputs agree on the exponents of all primes above $e^{36}$. They also agree on which primes from a selected set of smaller primes occur exactly once. Cancelling these common factors allows the earlier computation and a lemma on adjoining primes to be used on the remaining parts. This produces a candidate set $K$.

The two estimates used are $`d(K)>0.82826695`$ and $`\overline d(B)<0.028154`$, where the bar denotes upper natural density. Any partner of an input in $K\setminus B$ must belong to $B$. This makes $F$ injective on $K\setminus B$, so partners chosen for different inputs there are distinct. Since $`x^4\le F(x)\le\zeta(4)x^4<1.02^4x^4`$, the partner of $n\le N$ is less than $1.02N$. Subtracting the exceptions up to $N$ and those up to $1.02N$ gives

```math
d\ge d(K)-2.02\overline d(B)>0.82826695-2.02\cdot0.028154=0.77139587.
```

**Verification scope.** The computation up to $10^{17}$ and the full set of lemmas and calculations for the candidate and exceptional sets are outside this release. Parts of the calculation used double precision with rounding margins. There was no full interval-arithmetic audit. The included Lean proof establishes $`0<d<1`$. It does not certify the 77.139% bound. Whether $`d>0.90`$ remains open in this work.
