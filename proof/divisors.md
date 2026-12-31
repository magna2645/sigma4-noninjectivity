# A separate proof by counting divisors

[日本語の論文（第1節の基本不等式）](../paper/sigma4-ja.pdf) · [Recipe](../generation/README.md) · [Previous results](../records/README.md)

**Scope.** The two files of this larger example must be regenerated. The [main proof](forest.md) has its own complete data. Neither proof depends on the other.

Take $r$ distinct odd primes $p_i$, put $`N=\prod_i p_i`$ and set $A=\sigma_4(N)$. For every subset $I$ of the indices, the integer $`\prod_{i\in I}p_i`$ is a distinct divisor of $N$ and its image is $`\prod_{i\in I}(p_i^4+1)`$, a divisor of $A$. There are $2^r$ inputs. The largest number $K$ of these inputs giving one value therefore satisfies

```math
K\ge\frac{2^r}{\tau(A)}.
```

For an ordinary divisor-sum example take $N=3\cdot7\cdot31\cdot127\cdot8191$. There are 32 inputs. Each ordinary divisor sum is a power of 2, and the exponent is at most $2+3+5+7+13=30$. This forces a repetition. In fact $`\sigma_1(3\cdot7)=\sigma_1(31)=32`$.

## The fourth-power computation

For $`r=8\,060\,573`$ the [previous computation](../records/direct.txt) checked the primality of the inputs and the exact equality

```math
\prod_i(p_i^4+1)=2^r\prod_q q^{e_q}.
```

Here $q$ runs over the primes up to $`200\,000\,000`$ congruent to 1 modulo 8, in increasing order. There are 2,769,023 such primes, with 2,476,865 positive exponents in this example. For an odd prime divisor of $p_i^4+1$ the order of $p_i$ is 8. The complete product equality rules out any missing factor, including larger primes. The calculation uses the primality of the $q$ in the factorization of $A$.

The product has 1,334,750,569 bits. The integer $`(r+1)\prod_q(e_q+1)=\tau(A)`$ has 8,053,671 bits. Consequently

```math
2^{8\,053\,670}\le\tau(A)<2^{8\,053\,671},
\qquad K>2^{8\,060\,573-8\,053\,671}=2^{6902}.
```

No optimality of the chosen primes or completeness of the search is required. The [input specification](../generation/families/divisor.json) records the target digests. The [C++ checker](../generation/trial.cpp) and [FLINT checker](../generation/check_product.py) compare both sides exactly. The proof does not identify two equal outputs explicitly.
