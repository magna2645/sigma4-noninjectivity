// Exhaustive cofactor search for A066109. No input files.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <tuple>
#include <vector>

using u64 = std::uint64_t;
using u128 = unsigned __int128;
constexpr u64 limit = 1'000'000'000;
constexpr u64 block = 1 << 15;
constexpr u64 mod = 45'045;  // 9 * 5 * 7 * 11 * 13
bool square[mod];

// Given x < hi^2, return floor(sqrt(x)).
u64 root(u128 x, u64 hi) {
    u64 lo = 0;
    while (hi - lo > 1) {
        u64 mid = (lo + hi) / 2;
        if (u128(mid) * mid <= x) lo = mid;
        else hi = mid;
    }
    return lo;
}

struct Sums {
    u128 fourth = 1;
    u64 second = 1, rest = 1;
    void extract(u64 p) {
        u64 power = 1, s = 1;
        u128 t = 1;
        do {
            rest /= p;
            power *= p*p;
            s += power;
            t += u128(power) * power;
        } while (rest % p == 0);
        second *= s;
        fourth *= t;
    }
};

int main() {
    std::vector<u64> primes;
    for (u64 p = 2; p*p <= limit; ++p) {
        bool prime = true;
        for (u64 q : primes) {
            if (q*q > p) break;
            if (p % q == 0) { prime = false; break; }
        }
        if (prime) primes.push_back(p);
    }
    for (u64 x = 0; x < mod; ++x) square[x*x % mod] = true;
    std::vector<std::tuple<u64,u64,u64>> rows;
    u64 checked = 0, squares = 0;
    #pragma omp parallel for schedule(dynamic) reduction(+:checked,squares)
    for (u64 start = 1; start <= limit; start += block) {
        const u64 end = std::min(limit + 1, start + block);
        std::vector<Sums> a(end - start);
        for (u64 m = start; m < end; ++m) a[m-start].rest = m;
        for (u64 p : primes) {
            if (p*p >= end) break;
            for (u64 m = (start+p-1)/p*p; m < end; m += p)
                a[m-start].extract(p);
        }
        for (u64 m = start; m < end; ++m) {
            Sums& r = a[m-start];
            if (r.rest > 1) r.extract(r.rest);
            ++checked;
            u64 g = std::gcd(r.second, u64(r.fourth % r.second));
            u128 w = 2 * (r.fourth / g) - 1;
            if (w % 8 != 1 || !square[w % mod]) continue;
            u64 p = root(w, u64(1) << 61);
            if (u128(p)*p != w) continue;
            ++squares;
            u64 v = root(p, u64(1) << 31);
            if (v*v == p) continue;
            #pragma omp critical
            rows.emplace_back(m, p, r.second/g);
        }
    }
    std::sort(rows.begin(), rows.end());
    std::cout << checked << ' ' << squares << ' ' << rows.size() << '\n';
    for (auto [m,p,b] : rows) std::cout << m << ' ' << p << ' ' << b << '\n';
}
