// Candidate generation for the squarefree sigma_4 pigeonhole criterion.
// Input p^4+1 at prime p, p <= 2^50. Partial extraction, not a primality certificate.
// Usage: choose L R B W path [first last], L <= p < R, inclusive B; W even and B <= 2^30.
// first and last partition the reduced residues r = 1,...,W-1 (not their indices), first <= r <
// last. p dividing W are not sampled. Output little-endian uint64 candidate primes (not sorted).
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <ctime>
#include <cstdlib>
#include <cmath>
#include <iostream>
#include <numeric>
#include <fstream>
#include <string>
#include <vector>
#include <memory>
#include <limits>
#include <stdexcept>
#include <utility>
#include <immintrin.h>
using namespace std;
using u8 = uint8_t;
using u32 = uint32_t;
using u64 = uint64_t;
using u128 = __uint128_t;
static_assert(endian::native == endian::little);
static double cpu() { return double(clock()) / CLOCKS_PER_SEC; }
static void check(bool f, const char *m) {
    if (!f)
        throw runtime_error(m);
}
static u64 pw64(u64 a, u64 n, u64 p) {
    u64 b = 1;
    while (n) {
        if (n & 1)
            b = u128(b) * a % p;
        a = u128(a) * a % p;
        n >>= 1;
    }
    return b;
}
static bool mr(u64 p) {
    if (p < 2)
        return false;
    for (u32 u : {2,  3,  5,  7,  11, 13, 17, 19, 23, 29, 31, 37, 41,
                  43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97}) {
        if (p % u == 0)
            return p == u;
    }
    int t = countr_zero(p - 1);
    for (u32 a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        u64 z = pw64(a, (p - 1) >> t, p);
        if (z == 1 || z == p - 1)
            continue;
        for (int j = 1; j < t; j++) {
            z = u128(z) * z % p;
            if (z == p - 1)
                break;
        }
        if (z != p - 1)
            return false;
    }
    return true;
}
static u32 pow32(u64 a, u32 n, u32 p) {
    u64 b = 1;
    while (n) {
        if (n & 1)
            b = b * a % p;
        a = a * a % p;
        n >>= 1;
    }
    return b;
}
static u32 inverse(u32 a, u32 q) {
    int64_t x = 0, y = 1;
    int64_t r = q, s = a;
    while (s) {
        auto d = r / s;
        x -= d * y;
        swap(x, y);
        r -= d * s;
        swap(r, s);
    }
    check(r == 1, "nonunit");
    return (x < 0 ? x + q : x);
}
struct Factor {
    u32 q, r, s, bits;
};
static vector<Factor> catalog(u32 b) {
    vector<bool> composite((b >> 1) + 1);
    for (u32 i = 3; i <= b / i; i += 2)
        if (!composite[i >> 1])
            for (u32 j = i * i; j <= b; j += i * 2)
                composite[j >> 1] = true;
    vector<Factor> f;
    f.reserve(b > 100 ? size_t(0.29 * b / log(b)) + 300 : 100);
    for (u32 p = 17; p <= b; p += 8)
        if (!composite[p >> 1]) {
            u32 r, s;
            u32 n = (p - 1) >> 3;
            for (u32 a = 2;; a++) {
                r = pow32(a, n, p);
                u64 z = u64(r) * r % p;
                if (z * z % p == p - 1) {
                    s = r * z % p;
                    break;
                }
            }
            u32 q = p, pre = 0;
            for (;;) {
                u32 bits = bit_width(q - 1);
                f.push_back({q, r, s, bits - pre});
                if (q > b / p)
                    break;
                auto lift = [&](u32 a) -> u32 {
                    // 4a^3*(-a/4) == 1 modulo p.
                    u32 t = (pow32(a, 4, q * p) + 1) / q;
                    u32 v = (u64(t) * a % p) * u64(inverse(4, p)) % p;
                    return a + v * q;
                };
                r = lift(r);
                s = lift(s);
                q *= p;
                pre = bits;
            }
        }
    sort(f.begin(), f.end(), [](auto &u, auto &v) { return u.q < v.q; });
    for (auto [q, r, s, w] : f) {
        check(r != s && r + s != q && pow32(r, 4, q) == q - 1 && pow32(s, 4, q) == q - 1 && w > 0 &&
                  w <= 30,
              "not two pairs of roots");
    }
    return f;
}
#ifndef BLOCK_BITS
#define BLOCK_BITS 20
#endif
#ifndef L1_BITS
#define L1_BITS 15
#endif
constexpr int N = BLOCK_BITS;
constexpr u32 S = u32(1) << N, MASK = S - 1, L1 = u32(1) << L1_BITS;
static_assert(12 <= L1_BITS && L1_BITS <= N && N <= 24);
static constexpr u32 PAK = 4096;
struct Packet {
    u32 count;
    Packet *next;
    alignas(64) u64 item[PAK];
};
struct Queue {
    Packet *top = nullptr;
};
class Buckets {
    vector<unique_ptr<Packet>> own;
    Packet *pool = nullptr;
    vector<Queue> q;
    u32 base = 0, nq = 0;
    void grow(Queue &a) {
        Packet *p = pool;
        if (p)
            pool = p->next;
        else {
            p = new Packet;
            own.emplace_back(p);
        }
        p->next = a.top;
        p->count = 0;
        a.top = p;
    }
    inline void place(Queue &a, u64 z) {
        Packet *p = a.top;
        if (__builtin_expect(!p || p->count == PAK, 0)) {
            grow(a);
            p = a.top;
        }
        p->item[p->count++] = z;
    }

  public:
    explicit Buckets(u32 lim) {
        nq = bit_ceil((lim >> N) + 2);
        q.resize(nq);
    }
    void clear() {
        base = 0;
        for (auto &v : q) {
            auto *p = v.top;
            v.top = nullptr;
            while (p) {
                auto *next = p->next;
                p->next = pool;
                pool = p;
                p = next;
            }
        }
    }
    void init(u32 i, u32 mod, u32 w) {
        place(q[i >> N], (u64(mod) << 32) | (w << 24) | (i & MASK));
    }
    inline void process(u8 *marks) {
        auto *p = q[base].top;
        q[base].top = nullptr;
        while (p) {
            for (u32 j = 0; j < p->count; j++) {
                auto z = p->item[j];
                u32 k = u32(z) & MASK;
                marks[k] += u8(z >> 24);
                u32 u = k + u32(z >> 32);
                auto &a = q[(base + (u >> N)) & (nq - 1)];
                place(a, (z & ~u64(MASK)) | (u & MASK));
            }
            auto *next = p->next;
            p->next = pool;
            pool = p;
            p = next;
        }
        base = (base + 1) & (nq - 1);
    }
    size_t allocated() const { return own.size() * sizeof(Packet); }
};
struct State {
    u32 mod, pos, bits;
};
template <u32 sz> static inline void dense(u8 *marks, vector<State> &rows) {
    for (auto &row : rows) {
        auto [m, j, d] = row;
        if constexpr (sz == L1)
            while (j + 3 * m < sz) {
                marks[j] += d;
                marks[j + m] += d;
                marks[j + 2 * m] += d;
                marks[j + 3 * m] += d;
                j += 4 * m;
            }
        while (j < sz) {
            marks[j] += d;
            j += m;
        }
        row.pos = j - sz;
    }
}
struct Search {
    ofstream file;
    vector<u64> results;
    u64 left, right;
    u32 B, W;
    u64 nCandidate = 0, nPrime = 0, nTested = 0;
    double tInit = 0, tMark = 0, tPlace = 0, tPrime = 0;
    explicit Search(const char *path, u64 l, u64 r, u32 b, u32 w)
        : file(path, ios::binary), left(l), right(r), B(b), W(w) {
        check(file.good(), "cannot open output");
    }
    void possible(u64 p, u32 score) {
        if (p >= right || p < left || p < 3 || score < 4 * (bit_width(p) - 1) - 1)
            return;
        nCandidate++;
        if (mr(p)) {
            results.push_back(p);
            nPrime++;
        }
    }
    void scan(u8 *marks, u64 p0) {
        const u32 work = 2048;
        for (u32 j = 0; j < S; j += work) {
            u64 p = p0 + u64(j) * W;
            if (p >= right)
                break;
            int threshold = 4 * (int(bit_width(p)) - 1) - 1;
            threshold = max(1, threshold);
#ifdef __AVX512BW__
            auto t = _mm512_set1_epi8(char(threshold));
            for (u32 i = j; i < j + work; i += 64) {
                auto z = _mm512_loadu_si512(marks + i);
                u64 v = _mm512_cmpge_epu8_mask(z, t);
                while (v) {
                    auto k = countr_zero(v);
                    possible(p0 + u64(i + k) * W, marks[i + k]);
                    v &= v - 1;
                }
            }
#else
            for (u32 i = j; i < j + work; i++)
                if (marks[i] >= threshold)
                    possible(p0 + u64(i) * W, marks[i]);
#endif
        }
    }
    void start(u32 first, u32 last) {
        auto cat = catalog(B);
        cerr << "root_pairs " << cat.size() << " cpu " << cpu() << endl;
        vector<State> low, med;
        Buckets large(B);
        vector<u8> marks(S);
        vector<u32> inv(W);
        for (u32 j = 1; j < W; j++)
            if (gcd(j, W) == 1)
                inv[j] = inverse(j, W);
        for (u32 r = first; r < last; r++)
            if (inv[r]) {
                u64 start = left + (r + W - left % W) % W;
                if (start >= right)
                    continue;
                auto t = cpu();
                low.clear();
                med.clear();
                large.clear();
                for (auto [q, a, b, w] : cat) {
                    u32 ik = inv[q % W];
                    if (!ik)
                        continue; // root modulo a prime dividing W is outside the selected factor
                                  // set
                    u32 v = (u64(ik) * q - 1) / W; // v W == -1 modulo q
                    u32 y = (start % q) * v % q;
                    auto add = [&](u32 k) {
                        if (q <= L1 / 2)
                            low.push_back({q, k, w});
                        else if (q <= S)
                            med.push_back({q, k, w});
                        else
                            large.init(k, q, w);
                    };
                    for (u32 s : {a, b}) {
                        u32 j = u64(v) * s % q;
                        add(y < j ? y + q - j : y - j);
                        add(y + j < q ? y + j : y + j - q);
                    }
                }
                tInit += cpu() - t;
                results.clear();
                for (u64 st = start; st < right; st += u64(S) * W) {
                    t = cpu();
                    for (u32 i = 0; i < S; i += L1) {
                        memset(marks.data() + i, 0, L1);
                        dense<L1>(marks.data() + i, low);
                    }
                    dense<S>(marks.data(), med);
                    tMark += cpu() - t;
                    t = cpu();
                    large.process(marks.data());
                    tPlace += cpu() - t;
                    t = cpu();
                    scan(marks.data(), st);
                    tPrime += cpu() - t;
                    nTested += min<u64>(S, (right - 1 - st) / W + 1);
                }
                file.write(reinterpret_cast<const char *>(results.data()),
                           results.size() * sizeof(u64));
                file.flush();
                check(bool(file), "write");
                cerr << "residue " << r << " tested " << nTested << " accepted " << nPrime
                     << " through " << last << " cpu " << cpu() << " bytes " << large.allocated()
                     << endl;
            }
    }
};
int main(int argc, char **argv) {
    check(argc == 6 || argc == 8, "choose L R B W output [first last]");
    u64 l = stoull(argv[1]), e = stoull(argv[2]), b = stoull(argv[3]), w = stoull(argv[4]);
    check(l > 0 && l < e && e <= 1 + (1ull << 50) && b >= 17 && b <= (1u << 30) && w >= 2 &&
              w <= (1u << 18) && w % 2 == 0,
          "argument ranges");
    auto first = argc == 8 ? stoull(argv[6]) : 1ull, last = argc == 8 ? stoull(argv[7]) : w;
    check(1 <= first && first < last && last <= w, "residues");
    Search a(argv[5], l, e, b, w);
    a.start(first, last);
    cout << "range " << l << " " << e << " threshold " << b << " wheel " << w << " start " << first
         << " end " << last << " block " << S << " L1 " << L1 << '\n';
    cout << "slots " << a.nTested << " candidates " << a.nCandidate << " primes " << a.nPrime
         << " setup " << a.tInit << " mark " << a.tMark << " large " << a.tPlace << " select "
         << a.tPrime << " cpu " << cpu() << endl;
}
