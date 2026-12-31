// Match a given exponent table to its individual rows.
// Optional selection aid. Requires the supplied full list of small-prime counts.
#include <gmpxx.h>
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
using Z = mpz_class;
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
constexpr I Page = I(1) << 18;
struct Item {
    I row;
    Z part;
};
struct Atlas {
    I B;
    vector<I> q, remaining;
    vector<vector<I>> list;
    U weight = 0;
    Atlas(I b, const vector<I> &e) : B(b), remaining(b / 8 + 1) {
        vector<bool> used(b / 2 + 1);
        size_t pos = 0;
        for (U i = 3; i <= B; i += 2)
            if (!used[i / 2]) {
                for (U j = i * i; j <= B; j += i * 2)
                    used[j / 2] = true;
                if (i % 8 == 1) {
                    must(pos < e.size(), "short table");
                    I v = e[pos++];
                    if (v)
                        q.push_back(I(i));
                    weight += v;
                    remaining[i / 8] = v;
                }
            }
        must(pos == e.size() && !q.empty(), "table");
        // Spread small primes across the halves. Only the row output is sorted.
        sort(q.begin(), q.end(),
             [](I a, I c) { return I((a >> 3) * 2654435761u) < I((c >> 3) * 2654435761u); });
    }
    Z product(size_t l, size_t r) const {
        if (r - l < 64) {
            Z z = 1;
            for (; l < r; l++)
                z *= q[l];
            return z;
        }
        size_t k = (l + r) / 2;
        Z a = product(l, k), b = product(k, r);
        a *= b;
        return a;
    }
    void accept(vector<Item> &dst, I row, Z v) {
        if (v == 1)
            return;
        if (v <= B) {
            I u = I(v.get_ui());
            if (u % 8 == 1 && remaining[u / 8]) {
                list[row].push_back(u);
                return;
            }
        }
        dst.push_back({row, std::move(v)});
    }
    void partition(vector<Item> &src, vector<Item> &a, vector<Item> &b, const Z &left) {
        // For each residual row t we need only left modulo t. The ordinary
        // product/remainder tree works with repeated or overlapping factors.
        size_t n = src.size();
        vector<Z> nodes(n);
        auto get = [&](size_t i) -> const Z & { return i < n ? nodes[i] : src[i - n].part; };
        for (size_t k = n - 1; k > 0; --k)
            nodes[k] = get(2 * k) * get(2 * k + 1);
        auto visit = [&](auto &&self, size_t k, const Z &upper) -> void {
            if (k >= n) {
                auto &x = src[k - n];
                Z g;
                mpz_gcd(g.get_mpz_t(), upper.get_mpz_t(), x.part.get_mpz_t());
                if (g == 1) {
                    b.push_back(std::move(x));
                    return;
                }
                if (g == x.part) {
                    a.push_back(std::move(x));
                    return;
                }
                Z v = 1;
                while (g != 1) {
                    v *= g;
                    mpz_divexact(x.part.get_mpz_t(), x.part.get_mpz_t(), g.get_mpz_t());
                    mpz_gcd(g.get_mpz_t(), x.part.get_mpz_t(), g.get_mpz_t());
                }
                accept(a, x.row, std::move(v));
                accept(b, x.row, std::move(x.part));
                return;
            }
            if (upper >= nodes[k])
                nodes[k] = upper % nodes[k];
            else
                nodes[k] = upper;
            self(self, 2 * k, nodes[k]);
            self(self, 2 * k + 1, nodes[k]);
        };
        visit(visit, 1, left);
    }
    void assign(vector<Item> src, size_t l, size_t r) {
        if (src.empty())
            return;
        must(l < r, "empty label block");
        if (r - l <= 24) {
            for (auto &x : src) {
                for (size_t j = l; j < r && x.part != 1; j++) {
                    while (mpz_divisible_ui_p(x.part.get_mpz_t(), q[j])) {
                        list[x.row].push_back(q[j]);
                        mpz_divexact_ui(x.part.get_mpz_t(), x.part.get_mpz_t(), q[j]);
                    }
                }
                must(x.part == 1, "row has unlisted label");
            }
            return;
        }
        size_t m = (l + r) / 2;
        vector<Item> a, b;
        a.reserve(src.size());
        b.reserve(src.size());
        partition(src, a, b, product(l, m));
        vector<Item>().swap(src);
        assign(std::move(a), l, m);
        assign(std::move(b), m, r);
    }
    static Z local(U x) {
        Z t = x;
        t *= t;
        t *= t;
        t += 1;
        t >>= 1;
        return t;
    }
    void page(const U *p, I n, ofstream &out) {
        list.clear();
        list.resize(n);
        vector<Item> v;
        v.reserve(n);
        for (I j = 0; j < n; j++)
            accept(v, j, local(p[j]));
        assign(std::move(v), 0, q.size());
        vector<I> words;
        words.reserve(12 * n);
        for (I j = 0; j < n; j++) {
            auto &a = list[j];
            sort(a.begin(), a.end());
            must(!a.empty(), "empty row");
            Z z = 1;
            for (I u : a) {
                must(u <= B && u % 8 == 1 && remaining[u / 8], "incorrect exponent tally");
                --remaining[u / 8];
                --weight;
                z *= u;
                words.push_back(u);
            }
            must(z == local(p[j]), "individual product");
            words.back() |= End;
        }
        out.write(reinterpret_cast<const char *>(words.data()), words.size() * sizeof(I));
        out.flush();
        must(out.good(), "write");
    }
};
static void run(int argc, char **argv) {
    must(argc == 5, "rows B sorted.p64 exponents.e32 output.rows");
    U b = stoull(argv[1]);
    must(b >= 17 && b <= 250000000, "label limit");
    must(!filesystem::exists(argv[4]), "destination exists");
    auto p = input<U>(argv[2]);
    U last = 1;
    must(p.size() <= 50000000, "bases");
    for (U x : p) {
        must(last < x && x % 2 && x <= U(1) << 50, "base order");
        last = x;
    }
    Atlas a(I(b), input<I>(argv[3]));
    must(a.weight <= p.size() * 50, "exponent total");
    const U n = a.weight;
    cout << "LABELS " << a.q.size() << " entries " << n << " cpu " << cpu() << endl;
    ofstream out(argv[4], ios::binary);
    must(out.good(), "output");
    for (size_t k = 0; k < p.size(); k += Page) {
        I w = I(min<size_t>(Page, p.size() - k));
        a.page(p.data() + k, w, out);
        cout << "ROWS " << k + w << " left " << a.weight << " cpu " << cpu() << endl;
    }
    out.close();
    must(out.good() && a.weight == 0, "row total");
    cout << "ACCOUNTED B " << b << " bases " << p.size() << " words " << n << " cpu " << cpu()
         << endl;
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
