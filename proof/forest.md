# The proof with 3,515,085 primes

[日本語の証明（第2・3節）](../paper/sigma4-ja.pdf) · [English paper](../paper/sigma4-en.pdf) · [Data](../data/README.md) · [Verification](../records/README.md)

The aim is to choose many different integers while giving their images under $\sigma_4$ few ways to vary. We give a proof here, including the exact rounding rules for the checkers.

## 1. From rows to integers

Take distinct odd primes $p_i$. In row $i$ write the factors of $p_i^4+1$, including repetitions. Every factor is an integer greater than one. Call a factor value a label. The label 2 occurs once in each row since $p_i^4+1\equiv 2\pmod {16}$.

For each bit vector $x$ choose the rows with $x_i=1$. Let $X_q(x)$ be the total number of occurrences of $q$ in those rows. The inputs $n(x)=\prod_i p_i^{x_i}$ are distinct by unique factorization. By multiplicativity,

$$
\sigma_4(n(x))=\prod_i (p_i^4+1)^{x_i}=\prod_q q^{X_q(x)}.
$$

Equal count vectors thus give equal values. The labels need not themselves be prime in this argument. We check the factorization **of each row**.

## 2. Fixing some counts

Consider just these rows. The occurrences of 17 and 41 form a path through all three rows.

| $p$ | $p^4+1$ | Occurrences of 17 | Occurrences of 41 |
|---:|---|---:|---:|
| 3 | $2\cdot 41$ | 0 | 1 |
| 331 | $2\cdot 17\cdot 41\cdot 8\,610\,913$ | 1 | 1 |
| 19 | $2\cdot 17\cdot 3\,833$ | 1 | 0 |

Ask for exactly one occurrence of each of the two labels. Selecting 331 forces omission of 3 and 19. Omitting 331 forces selection of both. The two choices have different remaining counts. This example explains the restriction alone.

In the full table let $J$ be the selected labels. Each occurs at most once per row. The bipartite graph with row vertices and selected label vertices has one edge per occurrence. We verify that it is a forest. For each selected label of degree $d$ allow only the central counts $\lfloor d/2\rfloor,\lceil d/2\rceil$. Put

$$
b_d=1+(d\bmod 2),\qquad m_d=\binom d{\lfloor d/2\rfloor}.
$$

Root each tree at a row. Each root bit has two choices. Once the parent bit of a label is fixed, exactly $b_dm_d/2$ assignments to its child bits are possible. Complementation pairs assignments with opposite parent bits. Each nonroot row is assigned once, so the number of roots is $r-\sum_{q\in J}(d_q-1)$, with $r$ the row count. Thus the allowed set $\mathcal A$ has size

$$
|\mathcal A|=2^r\prod_{q\in J}\frac{b_{d_q}m_{d_q}}{2^{d_q}}.
$$

## 3. A weighted pigeonhole argument

Draw $x$ uniformly from $\mathcal A$. For each $q$ choose probability weights $w_q$ positive on all attained counts. Write $W(X)=\prod_q w_q(X_q)$ and $L_q=\mathbb E[-\log_2 w_q(X_q)]$. If the largest number of inputs giving one output is $K$, then each count vector occurs at most $K$ times. The weights sum to one on the whole product of the supports. By the arithmetic–geometric mean inequality,

$$
K\ge\sum_{x\in\mathcal A}W(X(x))\ge|\mathcal A|\,2^{-\sum_q L_q}.
$$

There is no assumption of independence among labels. For $q\in J$ use weights $1/b_{d_q}$ so these factors cancel. It follows that

$$
\log_2 K\ge r-\sum_{q\in J}(d_q-\log_2 m_{d_q})-\sum_{q\notin J}L_q.
$$

For every remaining label put $d=d_q$, let $u_c$ count its occurrences in tree $c$ and put $Q=\sum_c u_c^2$. This includes repetitions within a row. Different components are independent under the uniform distribution on $\mathcal A$. Each row has probability $1/2$ by complementing all bits in its tree.

- Uniform weights on $0,\ldots,d$ give $L_q=\log_2(d+1)$.
- If $Q=d$, all occurrences are in different trees. Use the binomial probabilities $a_j/2^d$ where $a_j=\binom dj$. Then $L_q=d-2^{-d}\sum_j a_j\log_2 a_j$.
- In all cases $\operatorname{Var}(X_q)\le Q/4$. Each tree contributes a variable in $[0,u_c]$, whose variance is at most its mean squared deviation from $u_c/2$. Use the actual probabilities for $w_q$. For independent uniform $U$ on $[-1/2,1/2]$, the differential entropy in bits of $X_q+U$ is $L_q$, as its density is constant on each unit interval. A Gaussian of equal mean and variance has at least this entropy. Indeed, for the two densities $f,g$, Jensen's inequality gives $\int f\log_2(g/f)\le0$ and the quadratic $\log_2 g$ has equal expectations under both. Thus $L_q\le \tfrac12\log_2(2\pi e(Q/4+1/12))\le\tfrac12\log_2(57(3Q+1)/40)$, using $2\pi e<17.1$.

## 4. Replacing the estimates by integer tests

Set $s=256$. Write $\ell(z)$ for the bit length of an integer, including $\ell(0)=0$. For $z>0$, $\ell(z)-1=\lfloor\log_2 z\rfloor$ and $\ell(z-1)=\lceil\log_2 z\rceil$. For each selected label subtract $sd-(\ell(m_d^s)-1)$ from $sr$. For the other labels calculate

$$
C_U=\ell((d+1)^s-1),\quad C_B=sd-\left\lfloor 2^{-d}\sum_{j=0}^d a_j(\ell(a_j^s)-1)\right\rfloor,
$$

$$
C_V=\min\{k\in\mathbb Z_{\ge0}: 2^{2k}40^s\ge [57(3Q+1)]^s\}.
$$

Each applicable expression is an upper bound on the scaled cost. When $2\le d\le192$ and $Q=d$ use $\min(C_U,C_B)$. Otherwise use $C_U$ for the basic bound and $\min(C_U,C_V)$ for the stronger bound. In particular, the contribution of 2 uses the sum of squared tree sizes. The [recorded totals](../records/README.md) give

$$
256\log_2 K\ge 256\cdot3\,515\,085-876\,028\,653=23\,833\,107>256\cdot93\,098.
$$

Without the variance estimate the margin is still $11\,306\,606>0$. The [formal proof](../lean/README.md) uses this last positivity test for existence.
