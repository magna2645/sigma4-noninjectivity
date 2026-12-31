// Exhaustive verification of the first seven terms of OEIS A015762.
// C++20, GCC or Clang with 128-bit unsigned integers. No external data.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <vector>

using U = std::uint64_t;
using W = __uint128_t;
using List = std::vector<U>;
constexpr U X = 18998774935414523ULL;
constexpr U L = 137836043, T = 12000;
static_assert(L * L <= X && (L+1) * (L+1) > X);
static_assert(T*T*T*T / 2 <= L*L);

void check(bool b) { if (!b) throw std::runtime_error("verification failed"); }
U mul(U x, U y, U m) { return W(x) * y % m; }
U power(U x, U y, U m) {
    U z = 1;
    for (; y; y >>= 1, x = mul(x, x, m))
        if (y & 1) z = mul(z, x, m);
    return z;
}
U v2(U x) { return std::countr_zero(x); }
W R(U p) { return (W(p) * p * p * p + 1) / 2; } // p <= L
U Rmod(U p, U b) { return ((power(p, 4, 2*b) + 1) / 2) % b; }

std::vector<bool> prime(L+1, true);
List eligible, answers, small_primes;
void sieve() {
    prime[0] = prime[1] = false;
    for (U i = 2; i*i <= L; ++i) if (prime[i]) {
        for (U j = i*i; j <= L; j += i) prime[j] = false;
        small_primes.push_back(i);
    }
    std::vector<bool> ok(L/2+1, true);
    for (U p = 3; p <= L/2; p += 2)
        if (prime[p] && p%8 != 1)
            for (U j = p; j <= L/2; j += 2*p) ok[j] = false;
    for (U p = 3; p <= L; p += 16)
        if (prime[p] && ok[p/2]) eligible.push_back(p);
}
bool is_prime(U p) {
    if (p <= L) return prime[p];
    for (U i = 2; i*i <= p; ++i) if (prime[i] && p%i == 0) return false;
    return true;
}

// c contains 2^a and all odd prime powers of exponent at least 2.
struct Term { U p, e; };
std::vector<Term> core;
U pass2 = 0, passD = 0;
U sigma_mod(U m) {
    U prod = 1;
    for (auto [p, e] : core) {
        U x = power(p, 4, m), sum = 1;
        for (U j = 0; j < e; ++j) sum = (mul(sum, x, m) + 1) % m;
        prod = mul(prod, sum, m);
    }
    return prod;
}
void test_core(U c) {
    ++pass2;
    U D = 1;
    for (auto [p, e] : core) if (p != 2 && p%8 != 1)
        for (U j = 1; j < e; ++j) D *= p;
    if (D > 1 && sigma_mod(D) != 0) return;
    ++passD;
    check(X/c <= 100000);
    std::cout << "core " << c << ", max u = " << X/c << '\n';
    U phic = c;
    for (auto [p, e] : core) if (e) phic = phic/p*(p-1);
    for (U u = 1; u <= X/c; u += 2) if (std::gcd(u, c) == 1) {
        U rest = u, phi = phic;
        List ps;
        for (U p = 3; p*p <= rest; p += 2) if (rest%p == 0) {
            rest /= p;
            if (rest%p == 0) { rest = 0; break; }
            ps.push_back(p);
        }
        if (rest == 0) continue;
        if (rest > 1) ps.push_back(rest);
        for (U p : ps) phi *= p-1;
        U res = sigma_mod(phi);
        for (U p : ps) res = mul(res, power(p, 4, phi)+1, phi);
        if (res == 0) answers.push_back(c*u);
    }
}
void even_exponents(U c, U prev, int credit) {
    test_core(c);
    if (credit == 0) return;
    for (U p = prev+2; p*p <= X/c; p += 2) {
        int cost = int(v2(p-1));
        if (cost > credit || !prime[p] || c%p == 0) continue;
        U next = c;
        for (U e = 2; p*p <= X/next; e += 2) {
            next *= p*p;
            core.push_back({p, e});
            even_exponents(next, p, credit-cost);
            core.pop_back();
        }
    }
}
void odd_exponents(U c, U prev, int credit) {
    // A further odd exponent may restore a negative credit.
    if (c != 1 && credit >= 0) {
        for (U a = 0, z = 1; a <= U(credit+1) && z <= X/c; ++a, z *= 2) {
            core.push_back({2, a});
            even_exponents(c*z, 1, credit - (a ? int(a-1) : 0));
            core.pop_back();
        }
    }
    for (U p = prev+2; p*p*p <= X/c; p += 2) if (prime[p]) {
        U next = c*p;
        for (U e = 3; p*p <= X/next; e += 2) {
            next *= p*p;
            core.push_back({p, e});
            odd_exponents(next, p, credit+int(v2(e+1))-int(v2(p-1)));
            core.pop_back();
        }
    }
}

// Now n is squarefree. Fix all but the last two odd primes q and P.
U pairs_checked = 0, divisors_checked = 0, residues_checked = 0;
List factors[T+1];
void factor_small() {
    for (U p : eligible) {
        if (p > T) break;
        U v = U(R(p));
        for (U i = 17; i*i <= v; i += 8)
            if (prime[i]) while (v%i == 0) {
                factors[p].push_back(i);
                v /= i;
            }
        if (v > 1) factors[p].push_back(v);
    }
}
void try_divisors(U w, U B, U q, const List &f, U i, U d) {
    U P = 2*d+1;
    if (P > q && P%48 == 35) {
        ++divisors_checked;
        U b = B*d, res = Rmod(P, b);
        for (U v : f) res = mul(res, v, b);
        if (res == 0 && is_prime(P)) answers.push_back(w*P);
    }
    U lim = (X/w-1)/2/d;
    for (U j = i; j < f.size() && f[j] <= lim; ++j)
        if (j == i || f[j] != f[j-1])
            try_divisors(w, B, q, f, j+1, d*f[j]);
}

// Return exactly four roots modulo pe = ell^e. Each is verified directly.
List roots(U ell, U pe) {
    U phi = pe/ell*(ell-1);
    for (U a = 2; a < pe; ++a) {
        U y = power(a, phi/8, pe);
        if (power(y, 4, pe) != pe-1) continue;
        U z = power(y, 3, pe);
        List r{y, pe-y, z, pe-z};
        std::sort(r.begin(), r.end());
        check(std::adjacent_find(r.begin(), r.end()) == r.end());
        for (U v : r) check(power(v, 4, pe) == pe-1);
        return r;
    }
    throw std::runtime_error("no fourth root");
}
void join(List &r, U &step, U ell, U pe) {
    List next;
    U inv = power(step, pe/ell*(ell-1)-1, pe);
    check(step*inv%pe == 1);
    for (U y : roots(ell, pe)) for (U v : r)
        next.push_back(v+step*((y+pe-v%pe)*inv%pe));
    r.swap(next);
    step *= pe;
}
void try_residues(U m, W A, U B, U q) {
    U M = (q/2) / std::gcd(q/2, U(A%(q/2)));
    U rem = M, step = 48;
    List r{35};
    for (U p : small_primes) {
        if (p*p > rem) break;
        if (rem%p != 0) continue;
        U pe = 1;
        do { rem /= p; pe *= p; } while (rem%p == 0);
        join(r, step, p, pe);
    }
    if (rem > 1) join(r, step, rem, rem);
    check(step == 48*M);
    W C = R(q);
    U lim = X/(m*q);
    for (U v : r) {
        if (v <= q) v += ((q-v)/step+1)*step;
        for (U P = v; P <= lim; P += step) {
            ++residues_checked;
            U d = P/2;
            if (mul(U(A%d), U(C%d), d) != 0) continue;
            U b = B*(q/2)*d;
            if (mul(mul(U(A%b), U(C%b), b), Rmod(P, b), b) == 0 &&
                is_prime(P)) answers.push_back(m*q*P);
        }
    }
}
List prefix;
void visit(U m, U B, U start) {
    for (U i = start; i < eligible.size(); ++i) {
        U q = eligible[i];
        if (q*q > X/m) break;
        ++pairs_checked;
        if (q <= T) {
            List f;
            if (m%2 == 0) f.push_back(17);
            for (U p : prefix) f.insert(f.end(), factors[p].begin(), factors[p].end());
            f.insert(f.end(), factors[q].begin(), factors[q].end());
            std::sort(f.begin(), f.end());
            try_divisors(m*q, B*(q/2), q, f, 0, 1);
        } else {
            // m <= X/T^2; A <= sigma_4(m) < 2*m^4 fits in 128 bits.
            W A = m%2 ? 1 : 17;
            for (U p : prefix) A *= R(p);
            try_residues(m, A, B, q);
        }
        if (q*q <= X/(m*q)) {
            prefix.push_back(q);
            visit(m*q, B*(q/2), i+1);
            prefix.pop_back();
        }
    }
}
int main() {
    std::cout << std::unitbuf;
    sieve();
    std::cout << "eligible q = " << eligible.size() << '\n';
    odd_exponents(1, 1, 0);
    std::cout << "cores passing two-adic and D tests = " << pass2 << ", " << passD << '\n';
    factor_small();
    for (U c : {1, 2}) {
        answers.push_back(c);
        U F = c == 1 ? 1 : 17;
        for (U d = 1; d <= F; ++d)
            if (F%d == 0 && is_prime(2*d+1)) answers.push_back(c*(2*d+1));
        visit(c, 1, 0);
    }
    std::cout << "prefix pairs = " << pairs_checked << "\ndivisor candidates = "
              << divisors_checked << "\nresidue candidates = " << residues_checked << '\n';
    std::sort(answers.begin(), answers.end());
    for (U n : answers) std::cout << n << '\n';
    check(answers == List{1, 2, 3, 6, 249, 498, X});
}
