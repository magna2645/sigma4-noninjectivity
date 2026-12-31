// Generate input for the Lean Lucas/Pratt checker.
// g++ -std=c++20 -O3 -Wall -Wextra pratt.cpp -o pratt
// ./pratt bases.p64 pratt.bin
//
// The input contains strictly increasing little-endian uint64 bases.
// The output is a stream of little-endian uint32 words:
//   table_size, root_index[base_count],
//   (p_lo, p_hi, a, absolute_dependency_offset, dependency_count)[table_size],
//   concatenated dependency indices (with repetitions).
// All indices and offsets start at zero. The caller supplies base_count.
// This generator is untrusted. Lean rechecks the table and the selected bases.

#include <array>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <ctime>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <unordered_map>
#include <vector>

using U = std::uint64_t;
using I = std::uint32_t;
static_assert(std::endian::native == std::endian::little);
constexpr U max_base = 40'000'000'000'000ULL;
constexpr I none = std::numeric_limits<I>::max();

static void require(bool b, const char *why) {
    if (!b) throw std::runtime_error(why);
}

static U pow_mod(U a, U e, U p) {
    U r = 1;
    while (e) {
        if (e & 1) r = static_cast<U>(__uint128_t(r) * a % p);
        e >>= 1;
        if (e) a = static_cast<U>(__uint128_t(a) * a % p);
    }
    return r;
}

struct Entry {
    U p;
    I a, start, len;
};

class Builder {
    std::vector<I> odd_primes;
    std::unordered_map<U,I> known;
    std::vector<Entry> table;
    std::vector<I> refs;

    // Since p < 2^46, p-1 has at most 45 factors with multiplicities.
    struct Factors {
        std::array<I,46> ids;
        I len = 0;
        void push(I i) {
            require(i != none && len < ids.size(), "missing prime factor certificate");
            ids[len++] = i;
        }
    };

    void factor(U n, Factors &f) {
        while (!(n & 1)) {
            f.push(add(2));
            n /= 2;
        }
        bool tried = false;
        for (I q : odd_primes) {
            if (U(q) * q > n) break;
            // A Fermat test only suggests when to try a recursive certificate.
            // Pseudoprimes that fail certification fall through to trial division.
            if (!tried && q > 251) {
                tried = true;
                if (pow_mod(2, n - 1, n) == 1) {
                    const I id = add(n);
                    if (id != none) {
                        f.push(id);
                        return;
                    }
                }
            }
            if (n % q) continue;
            const I id = add(q);
            do {
                f.push(id);
                n /= q;
            } while (!(n % q));
            tried = false;
        }
        if (n > 1) f.push(add(n));
    }

    I witness(U p, const Factors &f) const {
        if (p == 2) return 1;
        // Every distinct prime divisor of p-1 occurs in f. Repeated indices
        // are adjacent in the factorization returned by factor().
        for (U a = 2; a < p && a <= std::numeric_limits<I>::max(); ++a) {
            if (pow_mod(a, p - 1, p) != 1) return 0;
            bool ok = true;
            for (I k = 0; k < f.len; ++k) {
                if (k && f.ids[k] == f.ids[k-1]) continue;
                const U q = table[f.ids[k]].p;
                if (pow_mod(a, (p - 1) / q, p) == 1) {
                    ok = false;
                    break;
                }
            }
            if (ok) return static_cast<I>(a);
        }
        return 0;
    }

public:
    Builder(U limit, U count) {
        U m = 0;
        while ((m + 1) * (m + 1) <= limit) ++m;
        std::vector<bool> composite(m + 1);
        for (I q = 3; q <= m; q += 2) {
            if (composite[q]) continue;
            odd_primes.push_back(q);
            for (U i = U(q) * q; i <= m; i += 2 * q) composite[i] = true;
        }
        known.reserve(count * 2);
        table.reserve(count * 2);
        refs.reserve(count * 10);
    }

    I add(U p) {
        if (p < 2 || (p != 2 && !(p & 1))) return none;
        if (auto it = known.find(p); it != known.end()) return it->second;
        Factors f;
        factor(p - 1, f);
        const I a = witness(p, f);
        if (!a) return none;
        require(table.size() < none && refs.size() + f.len < none, "certificate too large");
        const I id = static_cast<I>(table.size());
        table.push_back({p, a, static_cast<I>(refs.size()), f.len});
        refs.insert(refs.end(), f.ids.begin(), f.ids.begin() + f.len);
        known.emplace(p, id);
        return id;
    }

    void save(const char *path, const std::vector<I> &roots) const {
        const U off = 1 + roots.size() + 5 * table.size();
        require(off + refs.size() <= none, "absolute word offset overflow");
        const I size = static_cast<I>(table.size());
        std::FILE *out = std::fopen(path, "wbx");
        require(out, "cannot create output (existing files are not overwritten)");
        auto emit = [out](const I *data, U n) {
            if (n && std::fwrite(data, sizeof(I), n, out) != n) {
                std::fclose(out);
                throw std::runtime_error("incomplete output");
            }
        };
        emit(&size, 1);
        emit(roots.data(), roots.size());
        for (const Entry &v : table) {
            const I row[] = {I(v.p), I(v.p >> 32), v.a, I(off + v.start), v.len};
            emit(row, 5);
        }
        emit(refs.data(), refs.size());
        require(std::fclose(out) == 0, "output close failed");
        std::cout << "bases " << roots.size() << " entries " << size
                  << " refs " << refs.size() << " words " << off + refs.size()
                  << " cpu_seconds " << double(std::clock()) / CLOCKS_PER_SEC << '\n';
    }
};

int main(int argc, char **argv) try {
    require(argc == 3, "usage: pratt bases.p64 pratt.bin");
    std::ifstream in(argv[1], std::ios::binary | std::ios::ate);
    require(in.good(), "cannot open input");
    const std::streamoff bytes = in.tellg();
    require(bytes > 0 && bytes % 8 == 0 && bytes / 8 <= none, "invalid input length");
    std::vector<U> bases(bytes / 8);
    in.seekg(0);
    in.read(reinterpret_cast<char *>(bases.data()), bytes);
    require(in.good() && in.peek() == std::char_traits<char>::eof(), "input changed");
    U last = 0;
    for (U p : bases) {
        require(p >= 2 && p > last && p <= max_base, "bases must increase in [2,4*10^13]");
        last = p;
    }
    Builder gen(bases.back(), bases.size());
    std::vector<I> roots;
    roots.reserve(bases.size());
    for (U p : bases) {
        const I id = gen.add(p);
        if (id == none) throw std::runtime_error("no Lucas certificate for " + std::to_string(p));
        roots.push_back(id);
    }
    gen.save(argv[2], roots);
    return 0;
} catch (const std::exception &e) {
    std::cerr << "pratt: " << e.what() << '\n';
    return 1;
}
