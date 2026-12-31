// Discard rows estimated to consume too many bits.
// Selection only. Every proposed sublist must pass a separate exact check.
#include <limits>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using I = uint32_t;
using S = int64_t;
static_assert(endian::native == endian::little && sizeof(unsigned long) == 8);
static double cpu() { return double(clock()) / CLOCKS_PER_SEC; }
static void must(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}

template <typename T> static vector<T> input(const string &name) {
    ifstream f(name, ios::ate | ios::binary);
    auto n = f.tellg();
    must(n > 0 && size_t(n) % sizeof(T) == 0, "empty or incomplete");
    vector<T> r(size_t(n) / sizeof(T));
    f.seekg(0);
    f.read(reinterpret_cast<char *>(r.data()), n);
    must(f.good(), "read");
    return r;
}

constexpr I End = I(1) << 31;

constexpr I bits = 20, scale = 1 << bits;
static I lg(I n) {
    must(n, "zero");
    I m = bit_width(n) - 1, z = m * scale;
    U v = U(n) << (31 - m);
    for (int i = bits - 1; i >= 0; --i) {
        v = v * v >> 31;
        if (v >= U(1) << 32) {
            v >>= 1;
            z |= I(1) << i;
        }
    }
    return z;
}
static I approx(I d) {
    // Quantized Shannon entropy for small fair binomial distributions.
    // For d>16 use a Gaussian estimate. Neither is used to prove a bound.
    static const I h[] = {0,       1048576, 1572864, 1899263, 2129279, 2304972,
                          2446707, 2565488, 2667784, 2757679, 2837896, 2910345,
                          2976413, 3037143, 3093339, 3145635, 3194539};
    if (d <= 16)
        return h[d];
    return lg(d) / 2 + 1097959;
}
// Modes other than 'single' are heuristic, even when the input rows
// are known to be arithmetically correct. Always recheck retained tables.
enum class Mode { standard, single, central, mixed };
static Mode parse(const string &s) {
    if (s == "standard")
        return Mode::standard;
    if (s == "single")
        return Mode::single;
    if (s == "central")
        return Mode::central;
    if (s == "mixed")
        return Mode::mixed;
    throw runtime_error("unknown selection mode");
}
static I estimate(I d, Mode mode) {
    I ordinary = approx(d);
    if (d < 2 || d > 32 || (mode != Mode::central && mode != Mode::mixed))
        return ordinary;
    U v = 1;
    for (I j = 1; j <= d / 2; ++j)
        v = v * (d + 1 - j) / j;
    I centered = d * scale - lg(I(v));
    if (mode == Mode::central || d <= 4)
        return centered;
    if (d >= 18)
        return ordinary;
    return I((U(18 - d) * centered + U(d - 4) * ordinary) / 14);
}
struct Work {
    I B, cut;
    Mode mode;
    vector<U> p;
    vector<I> words, start, deg, fee, ent;
    vector<uint8_t> active;
    I r;
    S total = 0;
    I cost(I u, I d) const { return u >= cut ? ent[d] : fee[d]; }
    explicit Work(I b, I minq, const string &data, const string &table, Mode how)
        : B(b), cut(minq), mode(how), p(input<U>(data)), words(input<I>(table)), deg(b / 8 + 1),
          active(p.size(), 1) {
        must(p.size() <= 50000000 && words.size() < numeric_limits<I>::max(), "dimensions");
        U last = 1;
        for (U x : p) {
            must(x > last && x % 2 && x <= U(1) << 50, "order");
            last = x;
        }
        r = I(p.size());
        I prev = 0;
        start.reserve(p.size() + 1);
        start.push_back(0);
        for (I i = 0; i < words.size(); i++) {
            I a = words[i];
            I q = a & ~End;
            must(q >= 17 && q <= B && q >= prev && q % 8 == 1, "row labels");
            ++deg[q >> 3];
            words[i] = q;
            if (a & End) {
                must(i + 1 - start.back() <= 50, "row length");
                start.push_back(i + 1);
                prev = 0;
            } else
                prev = q;
        }
        must(start.size() == p.size() + 1 && start.back() == words.size(), "row count");
        I top = *max_element(deg.begin(), deg.end());
        must(top < 50000000, "degree");
        fee.resize(top + 1);
        ent.resize(top + 1);
        for (I d = 0; d <= top; d++) {
            fee[d] = lg(d + 1);
            ent[d] = estimate(d, mode);
        }
        for (I j = 0; j < deg.size(); j++)
            if (deg[j])
                total += cost(j * 8 + 1, deg[j]);
        total += lg(r + 1);
    }
    template <bool erase> S take(I i) {
        S saving = lg(r + 1) - lg(r);
        I k = start[i], end = start[i + 1];
        while (k < end) {
            I q = words[k], h = k++;
            while (k < end && words[k] == q)
                ++k;
            I &d = deg[q >> 3];
            I n = k - h;
            must(d >= n, "count");
            saving += S(cost(q, d)) - cost(q, d - n);
            if constexpr (erase)
                d -= n;
        }
        if constexpr (erase) {
            active[i] = 0;
            --r;
            total -= saving;
        }
        return saving;
    }
    void show(I round) const {
        cout << "ROUND " << round << " rows " << r << " estimate_ticks " << (S(r) * scale - total)
             << " scale " << scale << " cpu " << cpu() << endl;
    }
    bool forced(I i) const {
        I k = start[i], end = start[i + 1];
        while (k < end) {
            I q = words[k], h = k++;
            while (k < end && words[k] == q)
                ++k;
            if (deg[q >> 3] == k - h)
                return true;
        }
        return false;
    }
    void sweep(I permille, I passes) {
        show(0);
        for (I round = 1; round <= passes && r; round++) {
            I old = r;
            for (size_t t = p.size(); t; --t) {
                auto j = I(t - 1);
                if (active[j] &&
                    (mode == Mode::single ? forced(j)
                                          : 1000 * take<false>(j) >= S(permille) * scale))
                    take<true>(j);
            }
            show(round);
            if (r == old)
                break;
        }
    }
    void output(const string &name, bool rows) const {
        ofstream table;
        if (rows) {
            table.open(name + ".rows", ios::binary);
            must(table.good(), "row output");
        }
        ofstream pf(name + ".p64", ios::binary), ef(name + ".e32", ios::binary);
        must(pf.good() && ef.good(), "output");
        I got = 0;
        for (I i = 0; i < p.size(); i++)
            if (active[i]) {
                pf.write(reinterpret_cast<const char *>(&p[i]), 8);
                if (rows) {
                    I last = start[i + 1] - 1, v = words[last] | End;
                    table.write(reinterpret_cast<const char *>(&words[start[i]]),
                                4 * (last - start[i]));
                    table.write(reinterpret_cast<const char *>(&v), 4);
                }
                ++got;
            }
        if (rows) {
            table.close();
            must(table.good(), "row write");
        }
        must(got == r, "count");
        vector<bool> w(B / 2 + 1);
        for (U q = 3; q <= B; q += 2)
            if (!w[q / 2]) {
                for (U j = q * q; j <= B; j += q * 2)
                    w[j / 2] = true;
                if (q % 8 == 1)
                    ef.write(reinterpret_cast<const char *>(&deg[q / 8]), 4);
            }
        pf.close();
        ef.close();
        must(pf.good() && ef.good(), "write");
    }
};
static void run(int argc, char **argv) {
    must(argc == 8 || argc == 9,
         "trim B data.p64 rows out minq permille passes [standard|single|central|mixed]");
    bool extra = argc == 9;
    Mode mode = extra ? parse(argv[8]) : Mode::standard;
    U b = stoull(argv[1]), q = stoull(argv[5]), lim = stoull(argv[6]), passes = stoull(argv[7]);
    string out = argv[4];
    must(17 <= b && b <= 250000000 && q <= b + 1 && lim <= 2000 && passes <= 10000, "bounds");
    if (out != "-")
        must(!filesystem::exists(out + ".p64") && !filesystem::exists(out + ".e32") &&
                 (!extra || !filesystem::exists(out + ".rows")),
             "output exists");
    Work pass(I(b), I(q), argv[2], argv[3], mode);
    pass.sweep(I(lim), I(passes));
    if (out != "-" && pass.r)
        pass.output(out, extra);
    cout << "ESTIMATE_ONLY " << pass.r << " cpu " << cpu() << endl;
}
int main(int argc, char **argv) {
    try {
        run(argc, argv);
        return 0;
    } catch (const exception &e) {
        cerr << "ERROR " << e.what() << endl;
        return 1;
    }
}
