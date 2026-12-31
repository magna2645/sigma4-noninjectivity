# What can the value tell us about the input?

[Overview](../README_en.md) · [日本語](recovery-ja.md) · [Other consequences](consequences-en.md)

**For squarefree positive integers, the sum of fourth powers of divisors reveals exactly which of 2, 3 and 5 divide the input.** Even removing the largest square factor of the output preserves this information. The argument uses no numerical table.

Write $F(n)=\sigma_4(n)$ and let $K(u)$ be the product of the primes that occur to an odd exponent in $u$. For example, $K(12)=3$. We prove for squarefree $a,b$ that

```math
F(a)/F(b)\in\mathbb Q^{\times 2}\quad\Longrightarrow\quad\gcd(a,30)=\gcd(b,30).
```

Thus if the inputs are coprime and give the same value, both are coprime to 30. Setting $b=1$ also covers square outputs.

## Three signs

If an odd prime $q$ divides $p^4+1$ for a prime $p$, then $p$ has order 8 modulo $q$. Hence $q\equiv1\pmod8$. This applies to every odd prime factor of $F(n)$ for squarefree $n$.

Take the odd part $M$ of such an output, or of its squarefree part. By the sum of two squares theorem write $M=A^2+B^2$ with $A$ odd and $B$ even. As $M\equiv1\pmod8$, we have $4\mid B$. Use the two Legendre symbols and one more sign

```math
\chi_3(M)=\left(\frac M3\right),\qquad
\chi_5(M)=\left(\frac M5\right),\qquad
\lambda(M)=(-1)^{B/4+(M-1)/8}.
```

The third sign is independent of the representation and completely multiplicative on this domain. Indeed, factor each prime $q$ as the norm of a Gaussian prime with odd real part and imaginary part divisible by 4. Every representation of $M$ with odd real part comes from choosing these factors or their conjugates with multiplicity, up to an overall sign, by unique factorization in the Gaussian integers. The parity of the imaginary part divided by 4 is unchanged under conjugation and negation. It adds under multiplication because both real parts are odd. The parity of $(M-1)/8$ adds as well.

For odd $p$,

```math
M_p=\frac{p^4+1}{2}=\left(\frac{p^2+1}{2}\right)^2+\left(\frac{p^2-1}{2}\right)^2.
```

The exponents $B/4=(p^2-1)/8$ and $(M_p-1)/8=((p^2-1)/8)((p^2+1)/2)$ have the same parity, giving $\lambda(M_p)=1$. For $p\ne3$ we have $M_p\equiv1\pmod3$, and for $p\ne5$ we have $M_p\equiv1\pmod5$. The exceptional primes give the following signs on the odd parts.

| $p$ | $F(p)$ | $\chi_3$ | $\chi_5$ | $\lambda$ |
|---:|---:|---:|---:|---:|
| 2 | 17 | $-1$ | $-1$ | $-1$ |
| 3 | $2\cdot41$ | $-1$ | $1$ | $1$ |
| 5 | $2\cdot313$ | $1$ | $-1$ | $1$ |

All three signs ignore square factors. For $M$ the odd part of $K(F(n))$, using brackets as indicators, we obtain

```math
(-1)^{[2\mid n]}=\lambda(M),\quad
(-1)^{[3\mid n]}=\lambda(M)\chi_3(M),\quad
(-1)^{[5\mid n]}=\lambda(M)\chi_5(M).
```

If the ratio of the outputs is a rational square, their squarefree parts agree. This proves the assertion.

For instance, $F(6)=1394$ has odd part $697=17\cdot41=11^2+24^2$. Here $\chi_3=1$, $\chi_5=-1$ and $\lambda=-1$. The three recovered signs are $-1,-1,+1$, detecting divisibility by 2 and 3 and excluding 5.
