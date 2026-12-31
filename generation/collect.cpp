// Stream sorted local tables into a new subfamily.
// Produces candidate data. Use an independent verifier on every final result.
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <limits>
#include <map>
#include <queue>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>
using namespace std;
using I = uint32_t;
using U = uint64_t;
using Wide = __uint128_t;
static_assert(endian::native == endian::little);
constexpr I endbit = I(1) << 31;
static void need(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
static double cpu() { return double(clock()) / CLOCKS_PER_SEC; }
template <class T> static bool nextword(ifstream &f, T &x) {
    if (f.read(reinterpret_cast<char *>(&x), sizeof(T)))
        return true;
    need(f.eof() && !f.bad() && f.gcount() == 0, "short word");
    return false;
}
template <class T> static void word(ofstream &f, T v) {
    f.write(reinterpret_cast<char *>(&v), sizeof(T));
    need(f.good(), "write");
}
struct Feed {
    ifstream primes, rows;
    U value = 1;
    bool seen = false;
    Feed(const char *p, const char *table) : primes(p, ios::binary), rows(table, ios::binary) {
        need(primes.good() && rows.good(), "input");
    }
    bool advance() {
        U x;
        if (!nextword(primes, x)) {
            I item;
            need(seen && !nextword(rows, item), "empty set or extra words");
            return false;
        }
        need(value < x && x % 2 && x <= (U(1) << 50), "odd primes, ascending");
        value = x;
        seen = true;
        return true;
    }
    I fetch(array<I, 50> &terms) {
        I previous = 0;
        for (I i = 0; i < terms.size(); i++) {
            I x = 0;
            need(nextword(rows, x), "missing entry");
            I q = x & (endbit - 1);
            need(q >= 17 && q % 8 == 1 && q >= previous && q <= 250000000, "label order or range");
            terms[i] = q;
            previous = q;
            if (x & endbit)
                return i + 1;
        }
        throw runtime_error("long row");
    }
};
// Bit length of an upper bound on the product. Not used to certify primality or rows.
struct Size {
    U m = 1, h = 0;
    void add(U f) {
        Wide v = Wide(m) * f;
        if (v >> 64) {
            v = (v + 0xffffffffu) >> 32;
            h += 32;
        }
        need(v > 0 && !(v >> 64), "product size");
        m = U(v);
    }
    U digits() const { return h + bit_width(m); }
};

struct Dataset {
    I B, count = 0;
    vector<I> freq;
    U first = 0, last = 0, words = 0;
    bool save;
    ofstream p, f, e;
    Dataset(I y, const string &prefix) : B(y), freq(B / 8 + 1), save(prefix != "-") {
        if (save) {
            for (string ext : {".p64", ".rows", ".e32"})
                need(!filesystem::exists(prefix + ext), "existing output");
            p.open(prefix + ".p64", ios::binary);
            f.open(prefix + ".rows", ios::binary);
            e.open(prefix + ".e32", ios::binary);
            need(p.good() && f.good() && e.good(), "output files");
        }
    }
    void add(U x, const array<I, 50> &a, I n) {
        need(0 < n && n <= a.size() && a[n - 1] <= B && x > last, "subset");
        if (!count)
            first = x;
        last = x;
        ++count;
        words += n;
        for (I j = 0; j < n; ++j)
            ++freq[a[j] >> 3];
        if (save) {
            word(p, x);
            for (I j = 0; j < n; ++j)
                word(f, I(a[j] | (j + 1 == n ? endbit : 0)));
        }
    }
    void finish() {
        need(count, "empty subset");
        Size bound;
        bound.add(U(count) + 1);
        map<I, I> hist;
        U used = 0, total = 0;
        vector<bool> marked(B / 2 + 1);
        for (U q = 3; q <= B; q += 2)
            if (!marked[q / 2]) {
                for (U d = q * q; d <= B; d += q * 2)
                    marked[d / 2] = true;
                if (q % 8 != 1)
                    continue;
                I k = freq[q / 8];
                if (save)
                    word(e, k);
                if (k) {
                    ++used;
                    total += k;
                    hist[k]++;
                    bound.add(U(k) + 1);
                }
            }
        need(total == words, "nonprime label");
        if (save) {
            p.close();
            f.close();
            e.close();
            need(p.good() && f.good() && e.good(), "output completion");
        }
        for (auto [d, z] : hist)
            cout << "DEG " << d << " " << z << '\n';
        cout << "CANDIDATE_ONLY B " << B << " rows " << count << " words " << words << " labels "
             << used << " first " << first << " last " << last << " bits_at_most " << bound.digits()
             << " gap " << (int64_t(count) - int64_t(bound.digits())) << " cpu " << cpu() << endl;
    }
};

static void run(int argc, char **argv) {
    need(argc >= 6 && argc % 2 == 0,
         "collect B max_prime out_prefix|- in1.p64 in1.rows [in2.p64 in2.rows ...]");
    U b = stoull(argv[1]), x = stoull(argv[2]);
    need(b >= 17 && b <= 250000000 && x > 1 && x <= (U(1) << 50), "bounds");
    Dataset out(I(b), argv[3]);
    vector<Feed> streams;
    streams.reserve((argc - 4) / 2);
    using Key = pair<U, I>;
    priority_queue<Key, vector<Key>, greater<Key>> heap;
    for (int j = 4; j < argc; j += 2) {
        streams.emplace_back(argv[j], argv[j + 1]);
        need(streams.back().advance(), "empty stream");
        heap.emplace(streams.back().value, I(streams.size() - 1));
    }
    U prev = 1, all = 0;
    array<I, 50> v{};
    while (!heap.empty()) {
        auto [p, k] = heap.top();
        heap.pop();
        need(p > prev, "duplicate base");
        need(++all <= 50000000, "too many rows");
        prev = p;
        auto &s = streams[k];
        I d = s.fetch(v);
        if (p <= x && v[d - 1] <= b)
            out.add(p, v, d);
        if (s.advance())
            heap.emplace(s.value, k);
    }
    cout << "INPUT streams " << streams.size() << " rows " << all << " max_base " << prev << " cpu "
         << cpu() << endl;
    out.finish();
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
