// Direct proof check. Requires only C++20 and GMP.
// By default test through sqrt(p). Use -DUSE_LUCAS to certify orders instead.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <chrono>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Word = uint64_t;
using Num = uint32_t;
using Big = mpz_class;
static_assert(endian::native == endian::little && sizeof(unsigned long) == 8);
static void valid(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
static double cpu() { return double(clock()) / CLOCKS_PER_SEC; }
template <class T> static vector<T> load(const string &path) {
    ifstream s(path, ios::binary | ios::ate);
    auto n = s.tellg();
    valid(n > 0 && n % sizeof(T) == 0, "incomplete file");
    vector<T> v(size_t(n) / sizeof(T));
    s.seekg(0);
    s.read(reinterpret_cast<char *>(v.data()), n);
    valid(s.good(), "read failed");
    return v;
}
static vector<Num> primes(Num top) {
    // Only odd candidates: bit i stands for 2i+1.
    vector<bool> marked(top / 2 + 1);
    vector<Num> r;
    for (Word d = 3; d <= top; d += 2)
        if (!marked[d / 2]) {
            r.push_back(d);
            for (Word j = d * d; j <= top; j += 2 * d)
                marked[j / 2] = true;
        }
    return r;
}
#ifdef USE_LUCAS
#include "lucas.hpp"
#elif !defined(SIMPLE)
// For odd d and positive w, d | w iff (w * inverse(d) mod 2^64) <= floor((2^64-1)/d).
// Multiplication by d on the small representative has no overflow, so congruence implies equality.
// These two unsigned multiplications intentionally have wraparound semantics.
static Word inv(Word d) {
    Word v = 1;
    for (int k = 0; k < 6; ++k)
        v *= 2 - d * v;
    valid(d * v == 1, "inverse");
    return v;
}
#endif
static void check_primes(const vector<Word> &p) {
    valid(!p.empty() && p.size() <= 50000000, "base count");
    Word previous = 1;
    for (auto u : p) {
        valid(u > previous && (u & 1) && u <= (Word(1) << 50), "need increasing odd bases <= 2^50");
        previous = u;
    }
#ifdef USE_LUCAS
    const Lucas proof;
    for (auto v : p)
        valid(proof.prove(v), "composite");
    cerr << "LUCAS bases " << p.size() << " cpu " << cpu() << endl;
#else
    Num root = 0;
    while (Word(root + 1) * (root + 1) <= p.back())
        ++root;
    vector<Num> test = primes(root);
#ifdef SIMPLE
    for (auto v : p)
        for (Word d : test) {
            if (d * d > v)
                break;
            valid(v % d != 0, "composite");
        }
#else
    vector<Word> inverses, limits;
    for (Word d : test) {
        inverses.push_back(inv(d));
        limits.push_back(numeric_limits<Word>::max() / d);
    }
    // Tiling is optional. For each block, test a common prefix, then its varying tail.
    constexpr size_t BATCH = 1024;
    size_t stop = 0;
    for (size_t l = 0; l < p.size(); l += BATCH) {
        size_t r = min(p.size(), l + BATCH);
        while (stop < test.size() && Word(test[stop]) * test[stop] <= p[l])
            ++stop;
        Word fail = 0;
        for (size_t j = 0; j < stop; j++) {
            Word a = inverses[j], limit = limits[j];
            for (size_t i = l; i < r; ++i)
                fail |= Word(p[i] * a <= limit);
        }
        valid(!fail, "composite in common prefix");
        for (size_t i = l + 1; i < r; i++) {
            for (size_t j = stop; j < test.size() && Word(test[j]) * test[j] <= p[i]; ++j)
                valid(p[i] % test[j] != 0, "composite in tail");
        }
    }
#endif
    cerr << "TRIAL bases " << p.size() << " root " << root << " last_divisor "
         << (test.empty() ? 0 : test.back()) << " cpu " << cpu() << endl;
#endif
}
template <class Term> static Big product(size_t n, Term factor) {
    // Iterative, with at most one partial product per binary digit.
    vector<Big> stack;
    for (size_t l = 0; l < n;) {
        Big block = 1;
        size_t r = min(l + 256, n);
        for (; l < r; l++)
            block *= factor(l);
        size_t j = 0;
        while (j < stack.size() && stack[j] != 0) {
            block *= stack[j];
            Big old(0);
            old.swap(stack[j]);
            ++j;
        }
        if (j == stack.size())
            stack.emplace_back();
        stack[j].swap(block);
    }
    Big result = 1;
    for (auto &b : stack)
        if (b != 0)
            result *= b;
    return result;
}
static Word length(const Big &v) { return mpz_sizeinbase(v.get_mpz_t(), 2); }
#ifdef WEIGHTED
#include "weights.hpp"
#endif
static int verify(int argc, char **argv) {
    valid(argc == 4 || argc == 5, "verify B p64 e32 [--control]");
    bool control = argc == 5;
    if (control)
        valid(string(argv[4]) == "--control", "unknown option");
    Word bound = stoull(argv[1]);
    valid(17 <= bound && bound <= 1100000000, "bad bound");
    const auto p = load<Word>(argv[2]);
    const auto e = load<Num>(argv[3]);
    const Word r = p.size();
    check_primes(p);
    vector<Num> q;
    for (Num d : primes(bound))
        if (d % 8 == 1)
            q.push_back(d);
    valid(q.size() == e.size(), "wrong number of factors");
    Word used = 0, weight = 0;
    for (Num x : e) {
        valid(Word(x) <= 200 * r, "impossible exponent");
        used += x != 0;
        weight += Word(x);
    }
    valid(weight <= 200 * r, "exponents too large");
    cerr << "LABELS " << q.size() << " nonzero " << used << " cpu " << cpu() << endl;
    Big left = product(r, [&](size_t i) -> Big {
        Big z = p[i];
        z *= z;
        z *= z;
        z += 1;
        valid(z % 16 == 2, "bad fourth power");
        return z;
    });
    cerr << "LEFT bits " << length(left) << " cpu " << cpu() << endl;
    Big right = product(e.size(), [&](size_t j) -> Big {
        Big t;
        mpz_ui_pow_ui(t.get_mpz_t(), q[j], e[j]);
        return t;
    });
    right <<= r;
    valid(left == right, "products differ");
    auto productBits = length(left);
    Big().swap(left);
    Big().swap(right);
    Big D = product(e.size(), [&](size_t j) -> Word { return Word(e[j]) + 1; });
    D *= r + 1;
    auto b = length(D);
    cout << "B " << bound << " r " << r << " smallest " << p.front() << " largest " << p.back()
         << " odd_labels " << q.size() << " odd_used " << used << " product_bits " << productBits
         << " divisor_bits " << b << " gap " << int64_t(r) - int64_t(b) << " cpu " << cpu() << endl;
#ifdef FOURTH
    // Each individual output uses only 2 and the primes in the product.
    const auto gap = int64_t(r) - 3 * int64_t(used + 1);
    cout << "FOURTH exponent " << gap << endl;
    if (p.front() > bound && gap > 0) {
        cout << "PASS perfect fourth powers, with coprime input and output" << endl;
        return 0;
    }
    cout << "INCONCLUSIVE fourth-power test" << endl;
#elif defined(WEIGHTED)
    if (cost::weigh(p, q, e)) {
        cout << "PASS weighted pigeonhole proof, sigma_4 is not injective" << endl;
        return 0;
    }
    cout << "INCONCLUSIVE weighted test" << endl;
#else
    if (b <= r) {
        cout << "PASS more inputs than divisors, sigma_4 is not injective" << endl;
        return 0;
    }
    cout << "INCONCLUSIVE arithmetic checked, divisor-count bound too large" << endl;
#endif
    return control ? 0 : 2;
}
int main(int argc, char **argv) {
    try {
        return verify(argc, argv);
    } catch (const exception &e) {
        cerr << "REJECT " << e.what() << endl;
        return 1;
    }
}
