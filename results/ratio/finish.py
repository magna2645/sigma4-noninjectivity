"""Verify the remaining cofactors and finish the A066109 search."""
from math import gcd, isqrt
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from prime_ratio import require, trial, witness


def reduced(m):
    """Recompute R(m) using geometric series identities."""
    q, a, b = 2, 1, 1
    while m > 1:
        if q*q > m:
            q = m
        if m % q == 0:
            v = q
            while m % q == 0:
                m //= q
                v *= q
            a *= v*v + 1
            b *= q*q + 1
        q += 1
    g = gcd(a, b)
    return a//g, b//g


def main():
    with open(sys.argv[1], encoding="ascii") as data:
        counts = tuple(map(int, next(data).split()))
        rows = [tuple(map(int, line.split())) for line in data]
    require(counts == (10**9, 57_900_551, 11) and len(rows) == counts[2])
    previous = 0
    candidates = []
    for m, p, b in rows:
        require(previous < m <= 10**9 and p > 1 and isqrt(p)**2 != p)
        previous = m
        require(reduced(m) == ((p*p+1)//2, b) and p % 2 == 1)
        if m < p and trial(p) and b % 5 != 0:
            candidates.append((m, p, b))
    require(candidates == [(4, 5, 1), (144, 173, 1)])

    divisors = {(5, 2): 17, (5, 3): 2593, (5, 4): 641,
                (173, 1): 769, (173, 2): 17}
    answers = []
    for m, p, b in candidates:
        t = 1
        while (n := m * p**(2**t-1)) <= 10**18:
            r = (p**(2**(t+1)) + 1)//2
            if (p, t) in divisors:
                d = divisors[p, t]
                require(1 < d < r and r % d == 0)
                print(n, "composite quotient, factor", d)
            else:
                if n == 20:
                    require(r == 313 and trial(r))
                else:
                    require(n == 667859663009001168)
                    require(r == 321890125642414371933129862358702881)
                    witness()
                answers.append(n)
            t += 1
    require(answers == [20, 667859663009001168])
    print("PASS", *answers)


if __name__ == "__main__":
    main()
