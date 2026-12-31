// Deterministic primality by the Lucas criterion.
// No table of probable-prime bases. See README.md.
#pragma once
#include <cstdint>
#include <stdexcept>
#include <vector>

class Lucas {
    using Word = std::uint64_t;
    static constexpr Word cut = Word(1) << 25;
    std::vector<bool> composite;
    std::vector<std::uint32_t> primes;
    static Word power(Word a, Word e, Word n) {
        Word t = 1;
        while (e) {
            if (e & 1)
                t = Word(__uint128_t(t) * a % n);
            a = Word(__uint128_t(a) * a % n);
            e >>= 1;
        }
        return t;
    }
    static bool witness(Word n, Word q) {
        for (Word a = 2; a < n; ++a) {
            // The first test for a=2 is shared by all q in prove().
            if (a != 2 && power(a, n - 1, n) != 1)
                return false;
            if (power(a, (n - 1) / q, n) != 1)
                return true;
        }
        return false;
    }

  public:
    Lucas() : composite(cut) {
        composite[0] = composite[1] = true;
        for (Word q = 2; q < cut; ++q)
            if (!composite[q]) {
                primes.push_back(std::uint32_t(q));
                for (Word x = q * q; x < cut; x += q)
                    composite[x] = true;
            }
    }
    bool prove(Word n) const {
        if (n < cut)
            return !composite[n];
        if (n >= cut * cut)
            throw std::invalid_argument("Lucas input out of range");
        if (n % 2 == 0 || power(2, n - 1, n) != 1)
            return false;
        Word r = n - 1;
        bool fresh = true;
        for (Word q : primes) {
            if (q * q > r)
                break;
            // Try proving the entire remaining factor once after stripping
            // small divisors. Its failure only causes additional divisions.
            if (fresh && q >= 101) {
                if (prove(r))
                    return witness(n, r);
                fresh = false;
            }
            if (r % q != 0)
                continue;
            if (!witness(n, q))
                return false;
            do {
                r /= q;
            } while (r % q == 0);
            fresh = true;
        }
        return r == 1 || (prove(r) && witness(n, r));
    }
};
