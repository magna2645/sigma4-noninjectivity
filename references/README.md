# References and scope

1. T. D. Noe. [OEIS A158915](https://oeis.org/A158915) (2009). The sequence concerns the least input admitting a repeated value for a given power. Existence of a pair for the fourth power ensures a least input exists by well-ordering. This work leaves its value undetermined.
2. P. Pollack and C. Pomerance. [Some problems of Erdős on the sum-of-divisors function](https://doi.org/10.1090/btran/10). *Transactions of the American Mathematical Society, Series B* **3** (2016), 1–26, especially pp. 23–24. See the counting of products on subsets of primes for the ordinary sum of divisors.
3. H. Fu. [On the noninjectivity of Jordan's totient functions](https://arxiv.org/abs/2609.23901), arXiv:2609.23901 (2026). The multiplicative function in that paper is different from the fourth-power sum considered here.
4. J. Sorenson and J. Webster. [Strong pseudoprimes to twelve prime bases](https://arxiv.org/abs/1509.00864), arXiv:1509.00864, Theorem 1.1. The Python primality check on odd bases above 37 uses the first twelve prime bases below the strict threshold $`318\,665\,857\,834\,031\,151\,167\,461`$. The primary C++ run uses a sieve and Lucas's criterion.

5. Y. Miwa. [Equal sums of fourth powers of divisors](https://hexagonmath.org/pdf/2612.11545v1), Hexagon 2612.11545v1 (2026), Theorem 1. A related proof by cube sections for primes at most $4.2\cdot10^{12}$, giving over $`2^{49\,959}`$ odd squarefree preimages. The forest computation uses primes up to $`39\,999\,865\,705\,853`$.
6. L. Becker, P. Ivanisvili, D. Krachun and J. Madrid. [Discrete Brunn–Minkowski Inequality for subsets of the cube](https://arxiv.org/abs/2404.04486v2), Theorem 1.4, equation (1.13). The two-set case gives the [coprime-pair count](../results/consequences-en.md). The paper credits Landau, Logan and Shepp and, independently, Brown, Keane, Moran and Pierce for the inequality.

7. J. L. Massey. [On the entropy of integer-valued random variables](https://www.isiweb.ee.ethz.ch/archive/massey_pub/pdf/BI527.pdf). *Beijing International Workshop on Information Theory* (1988), C-1.1–C-1.4, equation (7). Used for the variance bound in Lemma 3.1.
8. D. Hajela and P. Seymour. [Counting points in hypercubes and convolution measure algebras](https://doi.org/10.1007/BF02579363). *Combinatorica* **5** (1985), 205–214. The two-set inequality used in Corollary 5.1.

9. J. D. Vaaler. [A geometric inequality with applications to linear forms](https://doi.org/10.2140/pjm.1979.83.543). *Pacific Journal of Mathematics* **83** (1979), 543–553. The cube section theorem used by Miwa.
10. D. R. Woodall. [A theorem on cubes](https://doi.org/10.1112/S0025579300008913). *Mathematika* **24** (1977), 60–62. See also the two-set inequality in Hajela and Seymour above.

[Related examples](../results/examples-en.md) address [A015762](https://oeis.org/A015762), [A015770](https://oeis.org/A015770) and [A066109](https://oeis.org/A066109).

For the mathematical question, see also the [discussion on Mathematics Stack Exchange](https://math.stackexchange.com/questions/3781258). None of these links is needed to download the main input data.

[English paper](../paper/sigma4-en.pdf) · [日本語の論文](../paper/sigma4-ja.pdf) · [Contributions](../ACKNOWLEDGEMENTS.md)
