// First common term of A255334 and A255335. C++17, no input files.
#include <algorithm>
#include <cstdint>
#include <iostream>
#include <iterator>
#include <map>
#include <numeric>
#include <set>
#include <utility>
#include <vector>

using Int = std::uint64_t;
using Pair = std::pair<Int, Int>;
constexpr Int limit = 309'777'000;

Int radical(Int n) {
    Int r = 1;
    for (Int p = 2; p * p <= n; ++p) {
        if (n % p) continue;
        r *= p;
        do n /= p; while (n % p == 0);
    }
    return r * n;
}

Int sigma(Int n) {
    Int sum = 0;
    for (Int d = 1; d * d <= n; ++d) {
        if (n % d) continue;
        sum += d;
        if (d * d != n) sum += n / d;
    }
    return sum;
}

int main() {
    // Every w = a rad(a) is uniquely u^2 v^3 with v squarefree.
    // Group (a, rad(a)) by the reduced fraction sigma(w)/sigma(rad(w)).
    std::map<Pair, std::vector<Pair>> groups;
    Int count = 0;
    for (Int v = 1; v * v * v <= 2 * limit; ++v) {
        if (radical(v) != v) continue;
        const Int cube = v * v * v;
        for (Int u = 1; u * u * cube <= 2 * limit; ++u) {
            const Int w = u * u * cube, r = radical(w);
            const Int num = sigma(w), den = sigma(r);
            const Int g = std::gcd(num, den);
            groups[{num / g, den / g}].emplace_back(w / r, r);
            ++count;
        }
    }

    // Record distinct endpoints, allowing the larger partner to exceed limit.
    std::set<Int> smaller, larger;
    Int pairs = 0;
    for (auto& entry : groups) {
        auto& rows = entry.second;
        std::sort(rows.begin(), rows.end());
        for (std::size_t j = 1; j < rows.size(); ++j) {
            const auto [b, rb] = rows[j];
            for (std::size_t i = 0; i < j; ++i) {
                ++pairs;
                const auto [a, ra] = rows[i];
                const Int r = std::lcm(ra, rb);
                const Int x = r * a, y = r * b;
                for (Int t = 1; t <= limit / x; ++t) {
                    if (std::gcd(t, r) != 1 || radical(t) != t) continue;
                    smaller.insert(x * t);
                    if (y * t <= limit) larger.insert(y * t);
                }
            }
        }
    }

    const auto it = std::find_if(smaller.begin(), smaller.end(),
                                 [&](Int n) { return larger.count(n) != 0; });
    if (it == smaller.end()) return 1;
    const Int first = *it;
    const auto rank1 = 1 + std::distance(smaller.begin(), it);
    const auto rank2 = 1 + std::distance(larger.begin(), larger.find(first));
    std::cout << "bound = " << limit << ", cores = " << count
              << ", equal-ratio pairs = " << pairs << '\n'
              << "A255334(" << rank1 << ") = A255335(" << rank2
              << ") = " << first << '\n';

    // Recover every partner, checking the two original functions directly.
    const Int r = radical(first), s = sigma(first);
    std::set<Int> members;
    for (Int n = r; n < 2 * first; n += r)
        if (radical(n) == r && sigma(n) == s) members.insert(n);
    std::cout << "rad = " << r << ", sigma = " << s << "\nmembers =";
    for (Int n : members) std::cout << ' ' << n;
    std::cout << '\n';
    return first == 309'777'000 && rank1 == 60'830 && rank2 == 44'939
        && r == 18'330 && s == 1'069'286'400
        && members == std::set<Int>{263'952'000, 309'777'000, 364'418'730}
        ? 0 : 1;
}
