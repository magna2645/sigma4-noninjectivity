// Standalone check of the two forest inequalities.
// C++20 and GMP. Counts literal labels directly from the rows. No exponent
// table, Python, sieving of labels, or assumption on label primality.
// g++ -O3 -march=native -std=c++20 recount.cpp -lgmpxx -lgmp -o recount
// ./recount bases.p64 factors.rows selection.groups
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using Z = mpz_class;
using U = uint64_t;
using I = uint32_t;
constexpr I scale = 256, limit = 192, flag = I(1) << 31;
static_assert(endian::native == endian::little && sizeof(unsigned long) == 8);
static void check(bool x, const char *why) {
    if (!x)
        throw runtime_error(why);
}
static double secs() { return double(clock()) / CLOCKS_PER_SEC; }
template <class T> static bool word(ifstream &in, T &x) {
    if (in.read(reinterpret_cast<char *>(&x), sizeof(T)))
        return true;
    check(!in.bad() && in.eof() && in.gcount() == 0, "short word");
    return false;
}
static U size_bytes(ifstream &in) {
    check(in.good(), "open");
    auto n = in.tellg();
    check(n > 0, "empty");
    in.seekg(0);
    check(in.good(), "seek");
    return U(n);
}
#if defined(USE_LUCAS)
#include "../generation/lucas.hpp"
static void certify(const vector<U> &p) {
    const Lucas lucas;
    for (U x : p) check(lucas.prove(x), "composite");
    cout << "PRIMES method Lucas count " << p.size() << " cpu " << secs() << endl;
}
#elif defined(USE_TWELVE)
// Optional, for an additional check with Sorenson-Webster's theorem.
// The default uses every prime divisor candidate through the square root.
static bool prime(U p) {
    for (U a : {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37}) {
        if (p == a)
            return true;
        if (p % a == 0)
            return false;
        U odd = p - 1;
        while (odd % 2 == 0)
            odd /= 2;
        U x = 1, base = a;
        for (U t = odd; t; t >>= 1) {
            if (t & 1)
                x = U(__uint128_t(x) * base % p);
            base = U(__uint128_t(base) * base % p);
        }
        if (x == 1)
            continue;
        while (x != p - 1 && 2 * odd < p - 1) {
            x = U(__uint128_t(x) * x % p);
            odd *= 2;
        }
        if (x != p - 1)
            return false;
    }
    return true;
}
static void certify(const vector<U> &p) {
    for (U x : p)
        check(prime(x), "composite");
    cout << "PRIMES method twelve count " << p.size() << " cpu " << secs() << endl;
}
#else
static void certify(const vector<U> &p) {
    I m = 1;
    while (U(m + 1) * (m + 1) <= p.back())
        ++m;
    vector<uint8_t> composite(m + 1);
    vector<I> divisors;
    for (I i = 3; i <= m; i += 2)
        if (!composite[i]) {
            divisors.push_back(i);
            for (U k = U(i) * i; k <= m; k += 2 * i)
                composite[k] = 1;
        }
    U done = 0;
    for (U x : p) {
        for (U d : divisors) {
            if (d * d > x)
                break;
            check(x % d != 0, "composite");
        }
        if ((++done & 262143) == 0)
            cout << "CHECKED " << done << " cpu " << secs() << endl;
    }
    cout << "PRIMES method trial count " << p.size() << " root " << m << " cpu " << secs() << endl;
}
#endif

struct Union {
    vector<int> parent;
    I count;
    explicit Union(I n) : parent(n, -1), count(n) {}
    I root(I x) {
        I r = x;
        while (parent[r] >= 0)
            r = I(parent[r]);
        while (x != r) {
            I t = I(parent[x]);
            parent[x] = int(r);
            x = t;
        }
        return r;
    }
    void link(I i, I j) {
        I a = root(i), b = root(j);
        check(a != b, "cycle or same row twice");
        if (parent[a] > parent[b])
            swap(a, b);
        parent[a] += parent[b];
        parent[b] = int(a);
        --count;
    }
    U mass() const {
        U z = 0;
        for (int i : parent)
            if (i < 0)
                z += U(-i) * U(-i);
        return z;
    }
};

struct Input {
    vector<U> terms, p;
    // Numeric order is lexicographic order of (label,row).
    explicit Input(const char *data, const char *rows) {
        ifstream bases(data, ios::binary | ios::ate), table(rows, ios::binary | ios::ate);
        U m = size_bytes(bases), n = size_bytes(table);
        check(m % 8 == 0 && n % 4 == 0 && m / 8 <= 50000000 && n / 4 <= 2500000000ULL,
              "dimensions");
        p.reserve(m / 8);
        terms.reserve(n / 4);
        U x, prev = 1;
        Z z, a;
        while (word(bases, x)) {
            check(x > prev && x % 2 && x <= (U(1) << 50), "base order or range");
            prev = x;
            a = 2;
            for (I j = 0;; j++) {
                I v = 0;
                check(j < 50 && word(table, v), "row size");
                I q = v & (flag - 1);
                check(q >= 2, "small label");
                a *= q;
                terms.push_back(U(q) << 32 | p.size());
                if (v & flag)
                    break;
            }
            mpz_ui_pow_ui(z.get_mpz_t(), x, 4);
            check(z + 1 == a, "wrong row product");
            p.push_back(x);
        }
        I extra;
        check(!word(table, extra) && p.size() == m / 8 && terms.size() == n / 4, "length");
        sort(terms.begin(), terms.end());
        cout << "ROWS " << p.size() << " first " << p.front() << " last " << p.back() << " words "
             << terms.size() << " cpu " << secs() << endl;
    }
};
static U bits(const Z &n) {
    check(n > 0, "log argument");
    return mpz_sizeinbase(n.get_mpz_t(), 2);
}
static Z coeff(I d, I j) {
    Z b;
    mpz_bin_uiui(b.get_mpz_t(), d, j);
    return b;
}
static Z raise(const Z &x) {
    Z v;
    mpz_pow_ui(v.get_mpz_t(), x.get_mpz_t(), scale);
    return v;
}
static U bin(I d) {
    Z numerator = 0;
    for (I i = 0; i <= d; ++i) {
        Z b = coeff(d, i);
        numerator += b * (bits(raise(b)) - 1);
    }
    numerator >>= d;
    check(numerator >= 0 && numerator <= scale * d, "binomial cost");
    return min(bits(raise(Z(d) + 1) - 1), scale * d - numerator.get_ui());
}
// Verify the upper bound via its defining integer inequalities.
// No probability other than the explicitly counted configurations is used.
static U gaussian(U Q) {
    Z a = raise((3 * Z(Q) + 1) * 57), b = raise(40);
    U k = (bits(a) - bits(b)) / 2;
    while ((b << (2 * k)) < a)
        ++k;
    check(k && (b << (2 * k - 2)) < a && a <= (b << (2 * k)), "variance ceiling");
    return k;
}

struct Counts {
    I n;
    Union tree;
    vector<I> labels;
    map<I, U> selected, clean;
    map<pair<I, U>, U> other;
    U merged = 0, used = 0, exceptions = 0, all = 0;
    int64_t plain, variance;
    explicit Counts(I r) : n(r), tree(r), plain(0), variance(0) {}
    void groups(const char *file, const vector<U> &records) {
        ifstream in(file);
        check(in.good(), "open groups");
        string line;
        size_t left = 0;
        while (getline(in, line)) {
            // This checker expects canonical one-space-separated decimal integers.
            vector<I> cols;
            auto end = line.data() + line.size();
            const char *begin = line.data();
            for (;;) {
                I x;
                auto [p, ec] = from_chars(begin, end, x);
                check(ec == errc() && cols.size() < 33, "invalid group");
                cols.push_back(x);
                if (p == end)
                    break;
                check(*p == ' ', "group delimiter");
                begin = p + 1;
            }
            check(cols.size() >= 3, "short group");
            I q = cols[0], d = I(cols.size() - 1);
            check(q > 1 && (labels.empty() || labels.back() < q), "label order");
            labels.push_back(q);
            while (left < records.size() && (records[left] >> 32) < q)
                ++left;
            for (I j = 1; j <= d; ++j) {
                check(left < records.size() && records[left] == ((U(q) << 32) | cols[j]),
                      "support");
                ++left;
                if (j > 1)
                    tree.link(cols[1], cols[j]);
            }
            check(left == records.size() || (records[left] >> 32) > q, "partial support");
            selected[d]++;
            merged += d - 1;
        }
        check(in.eof() && !in.bad() && !labels.empty() && tree.count + merged == n, "forest");
    }
    void histogram(const vector<U> &records) {
        vector<I> roots;
        size_t pos = 0;
        for (size_t i = 0; i < records.size();) {
            I q = I(records[i] >> 32);
            size_t j = i + 1;
            while (j < records.size() && (records[j] >> 32) == q)
                ++j;
            ++all;
            if (pos < labels.size() && labels[pos] == q) {
                ++pos;
                i = j;
                continue;
            }
            I d = I(j - i);
            roots.clear();
            for (size_t k = i; k < j; k++)
                roots.push_back(tree.root(I(records[k])));
            sort(roots.begin(), roots.end());
            U Q = 0;
            for (I u = 0; u < d;) {
                I v = u + 1;
                while (v < d && roots[v] == roots[u])
                    ++v;
                Q += U(v - u) * (v - u);
                u = v;
            }
            check(Q >= d && Q <= U(d) * d, "second moment");
            if (Q > d)
                ++exceptions;
            if (Q == d && d >= 2 && d <= limit)
                ++clean[d];
            else
                ++other[{d, Q}];
            i = j;
        }
        check(pos == labels.size(), "missing selected labels");
        // Count the mandatory factor 2 separately, once in every row.
        ++other[{n, tree.mass()}];
    }
    void totals() {
        U c = 0, b = 0, u = 0, v = 0, gauss = 0;
        for (auto [d, k] : selected)
            c += k * (d * scale + 1 - bits(raise(coeff(d, d / 2))));
        for (auto [d, k] : clean) {
            b += k * bin(d);
            used += k;
        }
        for (auto [key, k] : other) {
            auto [d, Q] = key;
            U cost = bits(raise(Z(d) + 1) - 1), g = gaussian(Q);
            u += cost * k;
            v += min(g, cost) * k;
            if (g < cost)
                gauss += k;
        }
        // The row count is <= 5e7 and each row has <= 50 words.
        // Thus even the sum of scale*d over all coordinates fits in int64_t.
        plain = int64_t(n) * scale - int64_t(c + b + u);
        variance = int64_t(n) * scale - int64_t(c + b + v);
        cout << "FOREST selected " << labels.size() << " components " << tree.count << " labels "
             << all << " repeated " << exceptions << " binomial " << used << " gaussian " << gauss
             << " mass " << tree.mass() << endl;
        cout << "CHARGES central " << c << " binomial " << b << " uniform " << u << " remaining "
             << v << endl;
        cout << "BOUNDS scale " << scale << " T0 " << plain << " T " << variance << " cpu "
             << secs() << endl;
    }
};
static void verify(int argc, char **argv) {
    bool control = argc == 5 && string(argv[4]) == "--control";
    check(argc == 4 || control, "recount bases.p64 factors.rows selection.groups [--control]");
    Input data(argv[1], argv[2]);
    Counts cost(I(data.p.size()));
    cost.groups(argv[3], data.terms);
    cost.histogram(data.terms);
    cost.totals();
    vector<U>().swap(data.terms);
    certify(data.p);
    if (cost.variance > 0)
        cout << "PROVED one value has more than 2^" << (cost.variance - 1) / scale << " preimages"
             << endl;
    else if (control)
        cout << "INCONCLUSIVE" << endl;
    else
        throw runtime_error("inconclusive");
}
int main(int argc, char **argv) {
    try {
        verify(argc, argv);
        return 0;
    } catch (const exception &e) {
        cerr << "ERROR " << e.what() << endl;
        return 1;
    }
}
