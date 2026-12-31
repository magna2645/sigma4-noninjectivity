// Select complete supports for README.md.
// Search stage only. Use group_check.py or forest_check.py on the resulting file.
#include <limits>
#include <tuple>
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

struct Set {
    I q, start, d, count = 0, rank = 0;
    bool repeated = false, chosen = false;
};
struct Family {
    I B, r;
    vector<I> slot, members;
    vector<Set> groups;
    Family(I b, I n, const vector<I> &e, I lower, I upper) : B(b), r(n), slot(b / 8 + 1) {
        vector<bool> sieve(b / 2 + 1);
        size_t j = 0;
        for (U q = 3; q <= b; q += 2)
            if (!sieve[q / 2]) {
                for (U k = q * q; k <= b; k += q * 2)
                    sieve[k / 2] = true;
                if (q % 8 != 1)
                    continue;
                must(j < e.size(), "short table");
                I d = e[j++];
                if (q >= lower && d >= 2 && d <= upper) {
                    slot[q / 8] = I(groups.size() + 1);
                    groups.push_back({I(q), I(members.size()), d});
                    members.resize(members.size() + d);
                }
            }
        must(j == e.size(), "long table");
    }
    void read(const string &file) {
        ifstream is(file, ios::binary);
        must(is.good(), "rows input");
        I row = 0, prev = 0;
        vector<I> buffer(262144);
        const size_t L = buffer.size() * 4;
        while (is) {
            is.read(reinterpret_cast<char *>(buffer.data()), L);
            size_t size = is.gcount();
            must(size % 4 == 0, "partial word");
            for (size_t i = 0; i < size / 4; i++) {
                I w = buffer[i], q = w & ~End;
                must(row < r && q >= prev && q >= 17 && q <= B && q % 8 == 1, "input row");
                I ix = slot[q / 8];
                if (ix) {
                    auto &s = groups[ix - 1];
                    must(s.q == q && s.count < s.d, "label");
                    if (q == prev)
                        s.repeated = true;
                    members[s.start + s.count++] = row;
                }
                prev = q;
                if (w & End) {
                    row++;
                    prev = 0;
                }
            }
        }
        must(is.eof() && row == r && !prev, "missing rows");
        vector<I>().swap(slot);
        for (const auto &s : groups)
            must(s.count == s.d, "incomplete label");
    }
    void match(I upper, bool avoid, I cap) {
        // Prefer small cardinalities, even before the preceding odd cardinality.
        // At a fixed size, first try candidate groups with few other uses of their rows.
        vector<I> order = {2};
        for (I k = 4; k <= upper + 1; k += 2) {
            if (k <= upper)
                order.push_back(k);
            order.push_back(k - 1);
        }
        vector<I> count(r), work;
        vector<int32_t> tree(r, -1);
        auto root = [&](I i) {
            I j = i;
            while (tree[j] >= 0)
                j = I(tree[j]);
            while (i != j) {
                I k = I(tree[i]);
                tree[i] = int32_t(j);
                i = k;
            }
            return j;
        };
        // cap=0 means pairwise disjoint. Otherwise each new support must
        // meet distinct connected components with at most cap rows in total.
        auto admissible = [&](const Set &s, bool place) {
            I a[32] = {}, mass = 0;
            for (I i = 0; i < s.d; i++) {
                I x = root(members[s.start + i]);
                mass += I(-tree[x]);
                if ((cap && mass > cap) || (!cap && tree[x] != -1))
                    return false;
                for (I j = 0; j < i; ++j)
                    if (a[j] == x)
                        return false;
                a[i] = x;
            }
            if (place) {
                I best = a[0];
                for (I i = 1; i < s.d; ++i)
                    if (tree[a[i]] < tree[best])
                        best = a[i];
                for (I i = 0; i < s.d; ++i)
                    tree[a[i]] = int32_t(best);
                tree[best] = -int32_t(mass);
            }
            return true;
        };
        I n = 0, f = 0;
        for (I d : order) {
            work.clear();
            fill(count.begin(), count.end(), 0);
            for (I j = 0; j < groups.size(); j++) {
                auto &s = groups[j];
                if (s.repeated || s.d != d)
                    continue;
                if (!admissible(s, false))
                    continue;
                work.push_back(j);
                for (I l = 0; l < d; l++)
                    count[members[s.start + l]]++;
            }
            if (avoid) {
                for (I i : work) {
                    auto &s = groups[i];
                    for (I l = 0; l < d; l++)
                        s.rank += count[members[s.start + l]];
                }
                sort(work.begin(), work.end(),
                     [&](I a, I b) { return tie(groups[a].rank, a) < tie(groups[b].rank, b); });
            }
            I take = 0;
            for (I i : work) {
                auto &s = groups[i];
                if (!admissible(s, true))
                    continue;
                s.chosen = true;
                take++;
            }
            n += take;
            f += take * d;
            cout << "CARD " << d << " eligible " << work.size() << " used " << take << " cpu "
                 << cpu() << endl;
        }
        cout << "CANDIDATE_GROUPS " << n << " incidences " << f << " rows " << r << " largest "
             << -*min_element(tree.begin(), tree.end()) << " cpu " << cpu() << endl;
    }
    void save(const string &file) const {
        ofstream out(file);
        must(out.good(), "group output");
        for (const auto &s : groups)
            if (s.chosen) {
                out << s.q;
                for (I j = 0; j < s.d; j++)
                    out << " " << members[s.start + j];
                out << "\n";
            }
        out.close();
        must(out.good(), "write");
    }
};
static void run(int argc, char **argv) {
    must(argc == 9 || argc == 10,
         "centers B r exponents.e32 rows out.groups least_label maxcardinality score [cap]");
    U b = stoull(argv[1]), n = stoull(argv[2]), l = stoull(argv[6]), u = stoull(argv[7]),
      score = stoull(argv[8]), cap = argc == 9 ? 0 : stoull(argv[9]);
    must(17 <= b && b <= 250000000 && n > 0 && n <= 50000000 && l <= b && u >= 2 && u <= 32 &&
             score <= 1 && cap <= 50000000,
         "limits");
    must(!filesystem::exists(argv[5]), "destination exists");
    Family a(I(b), I(n), input<I>(argv[3]), I(l), I(u));
    a.read(argv[4]);
    a.match(I(u), bool(score), I(cap));
    a.save(argv[5]);
    cout << "SAVED cpu " << cpu() << endl;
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
