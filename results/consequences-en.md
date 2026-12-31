# Even the first and last 14,000 digits do not determine the input

[Overview](../README_en.md) · [日本語](consequences-ja.md) · [Main proof](../proof/forest.md) · [Numerical checks](check.py)

Suppose we know the decimal length of an integer, its first and last 14,000 digits, and its number of divisors. Does the sum of the fourth powers of its divisors then identify the integer?

**More than $2^{100}$ integers can agree on all of this information.** They can all be odd and squarefree. We prove this first, then explore what else follows from the same finite table. The shared digits and a specific pair of inputs with equal values remain unknown.

## 1. Matching both ends of the decimal expansion

Write $`\sigma_j(n)=\sum_{d\mid n}d^j`$, let $\tau(n)$ count the positive divisors of $n$, and let $\omega(n)$ count its distinct prime factors. The [main proof](../proof/forest.md) gives a set $U$ of $`K>2^{93\,098}`$ distinct integers with one common value of $\sigma_4$. Each member is a product of a subset of the $`r=3\,515\,085`$ distinct odd primes in the table.

Every odd prime $p$ satisfies $p^4+1\equiv 2\pmod {16}$. Thus, for every $u\in U$,

```math
\sigma_4(u)=\prod_{p\mid u}(1+p^4),\qquad
\omega(u)=v_2(\sigma_4(u)),\qquad \tau(u)=2^{\omega(u)}.
```

Here $v_2$ denotes the exponent of 2. All members therefore have the same number of prime factors and the same number of divisors.

**A short interval for all the inputs.** Put $A=\min U$ and $B=\max U$. All the primes in the table are at least 11. The only possible divisors of $u\in U$ between 2 and 23 are therefore $11,13,17,19,23$. The remaining divisors above 23 are odd. Since $x^{-4}$ decreases,

```math
\sum_{j\ge1}(23+2j)^{-4}\le\frac12\int_{23}^{\infty}x^{-4}\,dx=\frac1{6\cdot23^3}.
```

Pairing each divisor with its complement gives

```math
\frac{\sigma_4(u)}{u^4}=\sum_{d\mid u}d^{-4}
\le 1+\sum_{d\in\{11,13,17,19,23\}}d^{-4}+\frac1{6\cdot23^3}
<1+\frac1{7000}<\left(1+\frac1{28\,000}\right)^4.
```

Since $`B^4\le\sigma_4(B)=\sigma_4(A)`$, this gives $`B-A<A/28\,000`$.

**Counting the possible digits.** Let $`h=14\,000`$ and let $\ell$ be the number of decimal digits of $A$. We have $`2A>B\ge K>2\cdot10^{2h}`$, so the two blocks of $h$ digits are disjoint. For each $u\in U$ record

```math
\left\lfloor \frac{u}{10^{\ell-h}}\right\rfloor.
```

This one integer determines both the length and the first $h$ digits of $u$. If it has $h$ digits, then $u$ has $\ell$ digits and the record is the prefix. If it has $h+1$ digits, then $u$ has $\ell+1$ digits and dropping the last digit of the record gives the prefix. These are the only possibilities since $`B<2A`$.

Before rounding, the interval has length $`(B-A)/10^{\ell-h}<10^h/28\,000`$. Thus there are at most $`\lfloor10^h/28\,000\rfloor+2`$ records. Since $\gcd(u,10)=1$, the last digit is one of $1,3,7,9$, leaving at most $4\cdot10^{h-1}$ suffixes of length $h$. Now

```math
K>2^{93\,098}>2^{100}\left(\left\lfloor\frac{10^h}{28\,000}\right\rfloor+2\right)4\cdot10^{h-1}.
```

By the pigeonhole principle, more than $2^{100}$ inputs have the same length, prefix and suffix. They already have the same divisor count and the same fourth-power divisor sum.

**Infinitely many common values have this property.** Let $R$ be the product of all the primes in the table. They are all at least 11. For a sufficiently large multiple $L$ of Euler's totient $\varphi(R)$, we have $t=10^L+1\equiv 2\pmod R$. Thus $t$ is coprime to every member of the class. Multiplication by $t$ scales the values of $\sigma_4$ and $\tau$ by the same factors $\sigma_4(t)$ and $\tau(t)$ for every member. When $L$ exceeds the original decimal length, the decimal expansion of $tu$ consists of two copies of $u$ separated by zeros. The lengths and both ends still agree. The common values grow without bound as $L$ increases. The multiplied inputs need not be squarefree.

## 2. Counting coprime pairs and bounding their relative gap

**Cancellation.** For distinct $u,v\in U$ put $d=\gcd(u,v)$. Squarefreeness makes $d$ coprime to both $u/d$ and $v/d$. Cancelling $\sigma_4(d)$ by multiplicativity gives

```math
a=u/d,\qquad b=v/d,\qquad \gcd(a,b)=1,\qquad \sigma_4(a)=\sigma_4(b).
```

Both inputs exceed 1. Subtracting the contribution of the divisor 1 on each side gives two representations of one integer as sums of the same number of distinct fourth powers. The two sets of bases are disjoint.

**Relative gap.** List $U$ in ascending order. By Section 1, the $K-1$ consecutive gaps sum to less than $`\min U/28\,000`$. Choose the smallest gap and cancel the common factor of its endpoints. The ratio stays the same, so the resulting coprime pair satisfies

```math
0<\frac{b-a}{a}<\frac1{28\,000(K-1)}\le \frac1{28\,000\cdot 2^{93\,098}}<10^{-28\,029}.
```

The absolute difference $b-a$ can still be large.

**Number of pairs.** Encode each input in $U$ by its vector of prime choices. Let $`A\subseteq\{0,1\}^r`$ be the resulting set. Apply [Theorem 1.4, equation (1.13), in Becker, Ivanisvili, Krachun and Madrid](https://arxiv.org/pdf/2404.04486v2#page=4) to $A$ and $\mathbf 1-A$. We obtain

```math
|A-A|=|A+(\mathbf 1-A)|\ge |A|^{\log_2 3}>3^{93\,098}.
```

Take differences in the integer lattice. The products of primes at coordinates with entries $+1$ and $-1$ give precisely the two inputs after cancellation. Unique factorization recovers the difference vector from the ordered pair. Remove the zero vector and identify each vector with its negative. The number of coprime pairs $`a<b`$ is at least

```math
\frac{|A-A|-1}{2}>\frac{3^{93\,098}-1}{2}>2^{147\,555}.
```

The common value may vary from pair to pair. The relative gap bound applies to at least one of these pairs.

## 3. Prescribing the greatest common divisor

For every positive integer $g$ with $`\omega(g)\le93\,098`$, two distinct inputs with equal values of $\sigma_4$ can have greatest common divisor exactly $g$. This includes **every positive integer of at most 400,000 decimal digits**. Indeed, an integer with at least 93,099 distinct prime factors is at least $`93\,099!>10^{400\,000}`$.

Classify the members of $U$ by which primes dividing $g$ they contain. There are at most $`2^{93\,098}`$ classes. Choose distinct members of the same class and cancel their common factor as in Section 2. The remaining numbers $a,b$ are both coprime to $g$. The desired pair is $ga,gb$.

## 4. In every residue class

Fix any $`1\le m\le10^{25\,000}`$ and any integer $b$. Even among inputs $n\equiv b\pmod m$, **infinitely many values each have more than $2^{1764}$ preimages**.

First classify $u\in U$ by $\gcd(u,m)$. Squarefreeness gives at most $2^{\omega(m)}$ classes. Choose the largest and divide every member by this common factor. The resulting numbers are coprime to $m$ and again have equal values of $\sigma_4$. Retain the largest class sharing a single residue $c$ modulo $m$. Its size is at least

```math
\frac{K}{2^{\omega(m)}\varphi(m)}>2^{93\,098-8000-83\,334}=2^{1764},
```

since $`8000!>10^{25\,000}`$ and $`10^{25\,000}<2^{83\,334}`$.

Let $S$ be the product of the distinct primes dividing any of the retained inputs. Since $\gcd(S,m)=1$, the Chinese remainder theorem gives infinitely many positive integers $t$ satisfying

```math
t\equiv bc^{-1}\pmod m,\qquad t\equiv1\pmod S.
```

Omit the first condition when $m=1$. Multiplying every member by $t$ puts the inputs in the requested residue class and preserves equality of the values by multiplicativity. The common values are unbounded as $t$ increases.

## 5. When the input is coprime to its output

Exactly 44,935 of the primes in the table are at most $`B=200\,000\,000`$. Group the members of $U$ by their choice of these primes, take the largest group and divide out those common primes. More than $`2^{93\,098-44\,935}=2^{48\,163}`$ distinct inputs remain, all giving one value.

Every prime factor of each remaining input $n$ exceeds $B$. [Each row of the table](../data/README.md) represents $p^4+1$ as a product of factors at most $B$. Hence $\gcd(n,\sigma_4(n))=1$. Bounding the binomial expansion by a geometric series also gives

```math
1<\frac{\sigma_4(n)}{n^4}=\prod_{p\mid n}(1+p^{-4})
\le (1+B^{-4})^r\le\frac1{1-r/B^4}<1+10^{-26}.
```

The final inequality uses $`r(10^{26}+1)<B^4`$. For any two members $`a<b`$ of this group, $`(b/a)^4<1+10^{-26}`$ and hence $`b/a-1<10^{-26}`$.

## 6. Sums of divisors and sums of their squares

Use $R$ from Section 1. For each prime $p$ dividing $u\in U$, the exponent at $p$ increases from 3 to 7 in passing from $R^3$ to $R^3u^4$, and from 1 to 3 in passing from $R$ to $Ru^2$. Both changes multiply the respective local divisor sums by $1+p^4$. Thus

```math
\sigma_1(R^3u^4)=\sigma_1(R^3)\sigma_4(u),\qquad
\sigma_2(Ru^2)=\sigma_2(R)\sigma_4(u).
```

For each of $\sigma_1$ and $\sigma_2$, more than $`2^{93\,098}`$ inputs share one value **as well as the entire set of prime factors and the number of primes at each exponent**. The two formulas give separate families of inputs.

Comparing the local factors for squarefree $u$ also gives

```math
\sigma_4(u)=\frac{J_8(u)}{J_4(u)}
=\frac{\sigma_1(u^7)}{\sigma_1(u^3)}
=\frac{\sigma_2(u^3)}{\sigma_2(u)}
=\sigma^*(u^4).
```

Here $`J_j(n)=n^j\prod_{p\mid n}(1-p^{-j})`$ is Jordan's totient function and $`\sigma^*(n)=\sum_{d\mid n,\ \gcd(d,n/d)=1}d`$ is the sum of unitary divisors. Equality of ratios alone does not imply equality of numerators.

## 7. Inputs giving perfect squares or cubes

This part uses all subset products from the table and is independent of the multiplicity estimate in Section 1. **At least $`2^{1\,760\,705}-1`$ inputs $`n>1`$ give a square, and at least $2^{6325}-1$ give a cube.** These bounds count inputs. The squares or cubes may differ.

Among the factors used in the decompositions of $p_i^4+1$ there are 1,754,379 distinct odd labels. Including 2 gives $`s=1\,754\,380`$ labels. Let $a_{qi}$ count the occurrences of label $q$ in row $i$. For $`x_i\in\{0,1\}`$ we have

```math
n=\prod_{i=1}^r p_i^{x_i},\qquad
\sigma_4(n)=\prod_q q^{L_q(x)},\qquad L_q(x)=\sum_{i=1}^r a_{qi}x_i.
```

**Squares.** Making every $L_q(x)$ even amounts to solving $s$ homogeneous linear equations in $r$ variables over $\mathbb F_2$. The solution space has dimension at least $`r-s=1\,760\,705`$. Removing the empty product gives the first bound.

**Cubes.** Over $\mathbb F_3$, the polynomial

```math
P(x)=\prod_q(1-L_q(x)^2)
```

equals 1 when every $L_q(x)$ is divisible by 3, and 0 otherwise. We have $P(0)=1$. On the binary cube every positive power of a variable can be replaced by that variable, giving a multilinear polynomial of degree at most $2s$ with the same values.

A nonzero multilinear polynomial of degree $d$ in $r$ variables takes nonzero values on at least $2^{r-d}$ points of $`\{0,1\}^r`$. This is immediate for constants. If $`d>0`$, choose a variable in a highest-degree term and write the polynomial as $x_i Q+T$. The polynomial $Q$ in the remaining variables has degree $d-1$. By induction $Q$ is nonzero on at least $2^{(r-1)-(d-1)}$ assignments. For each such assignment at least one of $T$ and $Q+T$ is nonzero.

Applying this to $P$ and removing the empty product gives at least $2^{r-2s}-1=2^{6325}-1$ inputs.

## Verification scope

From the repository root, `python3 results/check.py` reads the two compressed tables of bases and exponents using only the standard library. It checks the hashes of the uncompressed files, row counts, number of small bases, number of distinct labels and the exact rational and integer inequalities above. Run `bash verify.sh full` separately to check primality, the row products and the main multiplicity bound. The deductions here are mathematical arguments beyond the [Lean 4 verification](../lean/README.md).
