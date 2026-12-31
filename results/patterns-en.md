# Every observed finite pattern recurs with positive density

[Overview](../README_en.md) · [日本語](patterns-ja.md) · [Density argument](density-en.md)

Collect all positive integers giving the same fourth-power divisor sum as $n$, and divide each by $n$.

```math
R(n)=\{m/n:m\ge1,\ \sigma_4(m)=\sigma_4(n)\}.
```

The set always contains 1. Its size gives the multiplicity. Counting its elements below 1 also gives the number of smaller inputs with the same output.

**Theorem.** Fix any distinct positive integers $`i_1,\ldots,i_h`$. The set of positive integers $t$ satisfying

```math
R(t+i_j)=R(i_j)\qquad(1\le j\le h)
```

has positive natural density.

Every finite pattern of multiplicities, ranks and ratios that occurs somewhere occurs again on a positive proportion of shifts. The output values themselves can change. The hypothesis that the pattern has already been realized matters.

## Proof

Use the [primitive pairs](density-en.md) obtained from two unequal inputs with the same output by removing all prime powers occurring to the same positive exponent in both. Let $E$ be the set of first coordinates of these ordered pairs. The key input is [summability](../lean/S4Lean/GlobalDensity.lean), namely $`\sum_{a\in E}1/a<\infty`$.

A primitive pair $(a,b)$ contributes $b/a$ to $R(n)$ whenever $a\mid n$ and $\gcd(n/a,ab)=1$. Multiplicativity and reduction to primitive pairs give all elements other than 1 this way. Each condition has period $a^2 b$.

**Existence of the limit.** Keep 1 and only contributions with $a\le Y$, writing the resulting set as $R_Y(n)$. There are finitely many pairs because $`b<2a`$, so $R_Y$ is periodic. A discrepancy between $`R_Y(t+i_j)`$ and $R(t+i_j)$ requires some $a\in E$ larger than $Y$ to divide $t+i_j$. For $1\le t\le X$ the number of exceptions over all shifts is at most

```math
\sum_{j=1}^h (X+i_j)\sum_{\substack{a\in E\\a>Y}}\frac1a.
```

Thus the periodic approximations $`R_Y(t+i_j)=R(i_j)`$ have arbitrarily small limiting error in proportion. This proves existence of density, and works for any fixed condition on the tuple of sets.

**Positivity.** Choose $`Y\ge\max_j i_j`$ with $`(\sum_j i_j)\sum_{a\in E,\ a>Y}1/a<1/2`$. Take $L$ a common multiple of the periods used in the truncation, and restrict $t$ to multiples of $L$. Then $`R_Y(t+i_j)=R_Y(i_j)=R(i_j)`$.

Within this progression the condition $a\mid t+i_j$ is possible only if $\gcd(a,L)\mid i_j$, in which case its relative density is $\gcd(a,L)/a\le i_j/a$. Hence exceptions with $`Y<a\le Z`$ have total relative density less than $1/2$. For $`a>Z`$ the earlier unrestricted estimate bounds the relative upper density by $`Lh\sum_{a\in E,\ a>Z}1/a`$. With $L$ fixed this goes to zero as $Z$ grows. The desired natural density is at least $`1/(2L)>0`$.

## Consequences

- If multiplicity $r$ occurs even once, the inputs with exactly that multiplicity have positive natural density.
- **Inputs with more than $`2^{93\,098}`$ preimages of their output have positive natural density.** Apply the theorem to a single input from the main proof. The approximation argument gives existence of the density for this threshold condition.
- If the first $h$ inputs are globally unique, the starting positions of runs of $h$ globally unique inputs have positive natural density. Take $i_j=j$.

The proof here uses the formalized summability result. The recurrence theorem itself has not been formalized in Lean.
