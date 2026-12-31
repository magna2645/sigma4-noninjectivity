# Three explicit examples involving divisor sums

[Overview](../README_en.md) · [日本語](examples-ja.md) · [Divisibility checker](labos.py) · [Prime quotient checker](prime_ratio.py)

The main counting argument does not identify a pair with equal fourth-power sums. For three related questions we can give explicit examples. They use the same product formula for divisor sums and are logically independent of non-injectivity.

## 1. Tripling an exponent can break divisibility

Write $\varphi$ for Euler's totient function and $`\sigma_s(n)=\sum_{d\mid n}d^s`$. On 27 May 2004, Labos Elemer proposed the following implication for $k=4$ in [A015762](https://oeis.org/A015762) and $k=12$ in [A015770](https://oeis.org/A015770), for all integers $t\ge 0$.

```math
\varphi(n)\mid\sigma_k(n)\quad\Longrightarrow\quad\varphi(n)\mid\sigma_{k(2t+1)}(n).
```

**Both implications fail at $t=1$.** The two integers are given by their complete factorizations in [the Python source](labos.py) and [the lists in the Japanese note](examples-ja.md). The last two columns give the reduced denominators of $`\sigma_s(N_k)/\varphi(N_k)`$.

| $k$ | Integer $N_k$ | Decimal digits | $s=k$ | $s=3k$ |
|---:|---|---:|---:|---:|
| 4 | $4\cdot17^{31}$ times 64 listed primes | 663 | 1 | 7 |
| 12 | $4\cdot137^{15}$ times 22 listed primes | 217 | 1 | 37 |

A squarefree input always satisfies the proposed implication because $1+p^k$ divides $1+p^{ku}$ for every odd $u$. Both examples contain $2^2$. Its factor $1+2^k+2^{2k}$ supplies a prime that disappears upon tripling the exponent.

### Exactly which exponents work?

For either of these two examples and every positive integer $s$,

```math
\varphi(N_k)\mid\sigma_s(N_k)\quad\Longleftrightarrow\quad s=ku\text{ for an integer }u\text{ with }\gcd(u,6)=1.
```

Indeed, put $H_b(X)=1+X+\cdots+X^{b-1}$. Each factor $\sigma_s(p^e)$ is $H_{e+1}(p^s)$, with $e+1$ among $2,3,16,32$. When $\gcd(u,6)=1$, raising a nontrivial $`b`$th root of unity to the power $u$ gives another nontrivial $`b`$th root for each such $b$. As $H_b$ is monic with simple roots, $H_b(X)$ divides $H_b(X^u)$ over the integers. The check at $s=k$ proves sufficiency.

For necessity, each of the following moduli is a prime divisor of the corresponding $\varphi(N_k)$. Modulo a prime $q$ the local factor is 1 when $p=q$, and otherwise repeats with period $q-1$ in $s$. The [checker](labos.py) tests a full period of each restriction.

| For $N_4$ | For $N_{12}$ | Necessary condition |
|---:|---:|---|
| 3457 | 769 | $4\mid s$ |
| 41 | 41 | $8\nmid s$ |
| 7 | 37 | For $s=4w$, the first column requires $3\nmid w$. The second requires $3\mid w$ and $9\nmid w$. |

Together these give precisely the claimed criterion. Hence both conjectures fail on these inputs exactly when $t\equiv1\pmod 3$. We make no claim of minimality or priority.

## 2. A prime quotient beyond 20

[OEIS A066109](https://oeis.org/A066109) asks if there is an input besides 20 for which $`\sigma_4(n)/\sigma_2(n)`$ is prime although $n$ is not an even power of a prime. Here is one.

```math
n=2^4\cdot3^2\cdot173^7=667859663009001168.
```

For each prime power the quotient is $(p^{2e+2}+1)/(p^2+1)$. The first two factors give $205\cdot73=14965=(173^2+1)/2$, so the product simplifies to

```math
P=\frac{\sigma_4(n)}{\sigma_2(n)}=\frac{173^{16}+1}{2}=321890125642414371933129862358702881.
```

The [checker](prime_ratio.py) enumerates the 120 divisors and verifies the complete factorization of $P-1$ by trial division. It checks $7^{P-1}\equiv1\pmod P$ and $\gcd(7^{(P-1)/q}-1,P)=1$ for every prime $q\mid P-1$. This gives order $P-1$ for 7 modulo $P$, which forces $P$ to be prime.

## Run both checks

Use Python 3.11 or later from the repository root. Both checks use only the standard library and work without the large data table. The first prints the decimal expansions of $N_4$ and $N_{12}$.

~~~sh
python3 results/labos.py
python3 results/prime_ratio.py
~~~
