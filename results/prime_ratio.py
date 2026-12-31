# Exact A066109 witness, standard Python 3 only.
from math import gcd, isqrt, prod


def require(condition):
    if not condition:
        raise ArithmeticError("failed certificate")


def trial(q):
    return q >= 2 and all(q % i for i in range(2, isqrt(q) + 1))


def lucas(n, base, factors):
    require(prod(q**e for q, e in factors) == n - 1)
    require(1 < base < n and pow(base, n - 1, n) == 1)
    for q, e in factors:
        require(e >= 1 and trial(q))
        require(gcd(pow(base, (n - 1)//q, n) - 1, n) == 1)


def witness():
    require(all(trial(q) for q in [2, 3, 173]))
    n = 2**4 * 3**2 * 173**7
    require(n == 667859663009001168)
    divs = {2**i * 3**j * 173**k
            for i in range(5) for j in range(3) for k in range(8)}
    require(len(divs) == 120 and all(n % d == 0 for d in divs))
    sigma2 = sum(d**2 for d in divs)
    sigma4 = sum(d**4 for d in divs)
    p = 321890125642414371933129862358702881
    require(2*p == 173**16 + 1)
    require(sigma4 == p*sigma2)
    factors = [(2, 5), (3, 1), (5, 1), (17, 1), (29, 1), (41, 1),
               (43, 1), (73, 1), (769, 1), (164513, 1), (582409, 1),
               (143446410721, 1)]
    lucas(p, 7, factors)
    print("n", n)
    print("number of divisors", len(divs))
    print("sigma_2", sigma2)
    print("sigma_4", sigma4)
    print("prime quotient", p)
    print("Lucas base 7 passed")


if __name__ == "__main__":
    witness()
