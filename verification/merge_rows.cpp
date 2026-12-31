// Merge per-row factors and match a known sorted prime list.
// Usage: merge_rows expected.p64 out.rows p1.p64 r1.rows [p2.p64 r2.rows ...]
// Recheck every product with read_rows.py, or verify the proposed smaller
// certificate independently. No claim of primality is made by this program.
#include <algorithm>
#include <bit>
#include <cstdint>
#include <ctime>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <queue>
#include <stdexcept>
#include <utility>
#include <vector>
using namespace std;
using U = uint64_t;
using I = uint32_t;
static_assert(endian::native == endian::little);
constexpr I End = I(1) << 31;
static void must(bool ok, const char *why) {
    if (!ok)
        throw runtime_error(why);
}
template <class T> bool pull(ifstream &in, T &a) {
    if (in.read(reinterpret_cast<char *>(&a), sizeof(T)))
        return true;
    must(in.eof() && in.gcount() == 0 && !in.bad(), "failed read");
    return false;
}
struct Source {
    ifstream p, f;
    U current = 1;
    Source(const char *a, const char *b) : p(a, ios::binary), f(b, ios::binary) {
        must(p.good() && f.good() && advance(), "empty stream");
    }
    bool advance() {
        U a;
        if (!pull(p, a)) {
            I extra;
            must(!pull(f, extra), "surplus rows");
            return false;
        }
        must(current < a && a % 2 && a <= (U(1) << 50), "prime order or range");
        current = a;
        return true;
    }
    I copy(ofstream &out) {
        I buffer[50], last = 1;
        for (I j = 0; j < 50; j++) {
            must(pull(f, buffer[j]), "missing row");
            I q = buffer[j] & ~End;
            must(q >= 17 && q <= 250000000 && q % 8 == 1 && q >= last, "label");
            if (buffer[j] & End) {
                out.write(reinterpret_cast<const char *>(buffer), 4 * (j + 1));
                must(out.good(), "output failed");
                return j + 1;
            }
            last = q;
        }
        throw runtime_error("row too long");
    }
};
static void run(int argc, char **argv) {
    must(5 <= argc && argc % 2 == 1 && argc <= 2051,
         "merge_rows expected.p64 out.rows p1.p64 r1.rows [p2.p64 r2.rows ...]");
    must(!filesystem::exists(argv[2]), "existing destination");
    ifstream expected(argv[1], ios::binary);
    must(expected.good(), "prime list");
    vector<Source> sources;
    using Key = pair<U, I>;
    priority_queue<Key, vector<Key>, greater<Key>> work;
    sources.reserve((argc - 3) / 2);
    for (int i = 3; i < argc; i += 2) {
        sources.emplace_back(argv[i], argv[i + 1]);
        work.emplace(sources.back().current, I(sources.size() - 1));
    }
    ofstream out(argv[2], ios::binary);
    must(out.good(), "output");
    U prev = 1, x, total = 0, n = 0;
    while (!work.empty()) {
        auto [u, j] = work.top();
        work.pop();
        must(++n <= 50000000 && pull(expected, x) && x == u && prev < u,
             "merged order or base mismatch");
        auto &s = sources[j];
        total += s.copy(out);
        if (s.advance())
            work.emplace(s.current, j);
        prev = u;
    }
    must(!pull(expected, x), "missing bases");
    out.close();
    must(out.good(), "close");
    cout << "MERGED bases " << n << " words " << total << " cpu "
         << double(clock()) / CLOCKS_PER_SEC << endl;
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
