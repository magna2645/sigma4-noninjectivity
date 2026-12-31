// Preparation of a certificate for the sigma_4 product counting argument.
// The evidence consists only of the base list and exponents. Interpretation
// and verification need neither this program nor any distribution model.
#include <gmpxx.h>
#include <algorithm>
#include <bit>
#include <cmath>
#include <cstdint>
#include <ctime>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = uint64_t;
using I = uint32_t;
using Z = mpz_class;
static_assert(sizeof(unsigned long) == 8 && endian::native == endian::little);

static void require(bool f, const char *m) {
    if (!f)
        throw runtime_error(m);
}
static double elapsed() { return double(clock()) / CLOCKS_PER_SEC; }
static U bits(const Z &n) { return mpz_sizeinbase(n.get_mpz_t(), 2); }
static Z powi(U a, I n) {
    Z x;
    mpz_ui_pow_ui(x.get_mpz_t(), a, n);
    return x;
}

template <class Leaf> static Z bulk(size_t l, size_t r, const Leaf &leaf) {
    if (l + 10 >= r) {
        Z t = 1;
        for (; l < r; l++)
            t *= leaf(l);
        return t;
    }
    auto m = (l + r) / 2;
    Z a = bulk(l, m, leaf), b = bulk(m, r, leaf);
    return a * b;
}
template <class T> static void output(const string &f, const vector<T> &a) {
    ofstream s(f, ios::binary);
    s.write(reinterpret_cast<const char *>(a.data()), sizeof(T) * a.size());
    s.close();
    require(s.good(), "write");
}

static vector<U> bases(char **begin, char **end) {
    vector<U> out;
    for (; begin != end; begin++) {
        ifstream stream(*begin, ios::binary | ios::ate);
        auto bytes = stream.tellg();
        require(bytes > 0 && bytes % 8 == 0, "input bytes");
        size_t n = out.size();
        out.resize(n + size_t(bytes) / 8);
        stream.seekg(0);
        stream.read(reinterpret_cast<char *>(out.data() + n), bytes);
        require(stream.good(), "short input");
    }
    sort(out.begin(), out.end());
    require(!out.empty() && out.size() < 50000000, "size");
    U before = 1;
    for (U p : out) {
        require(p > before && p <= 100000000000000000UL && (p & 1), "distinct odd bases");
        before = p;
    }
    return out;
}
static vector<I> labels(I b) {
    vector<bool> flag((b >> 1) + 1);
    for (I i = 3; i <= b / i; i += 2)
        if (!flag[i / 2])
            for (I j = i * i; j <= b; j += 2 * i)
                flag[j / 2] = true;
    vector<I> r;
    for (I i = 17; i <= b; i += 8)
        if (!flag[i / 2])
            r.push_back(i);
    return r;
}

// The modulus q^cap may be smaller than the true power. A zero residue
// proves only the indicated lower bound. After exact division another
// pass on the saturated coordinates accounts for any remaining exponents.
struct Bin {
    I q, e = 0, cap = 0, add = 0;

    void read(const Z &x) {
        require(cap > 0, "cap");
        if (x == 0) {
            add = cap;
            return;
        }
        if (!mpz_divisible_ui_p(x.get_mpz_t(), q)) {
            add = 0;
            return;
        }
        Z t, prime = q;
        auto n = mpz_remove(t.get_mpz_t(), x.get_mpz_t(), prime.get_mpz_t());
        require(n > 0 && n < cap, "residue");
        add = n;
    }
};
struct Chunk {
    size_t i, j;
    Z value;
};
static void update(vector<Bin> &a, size_t i, size_t j, const Z &root) {
    if (root == 0) {
        for (; i < j; i++)
            a[i].add = a[i].cap;
        return;
    }
    if (i + 1 == j) {
        a[i].read(root);
        return;
    }
    struct Node {
        Z val;
        int l = -1, r = -1;
        size_t k = 0;
        Node(Z z, int x = -1, int y = -1, size_t idx = 0) : val(std::move(z)), l(x), r(y), k(idx) {}
    };
    vector<Node> tree;
    tree.reserve(2 * (j - i));
    auto build = [&](auto &&self, size_t lo, size_t hi) -> int {
        if (lo + 1 == hi)
            tree.emplace_back(powi(a[lo].q, a[lo].cap), -1, -1, lo);
        else {
            auto m = (lo + hi) / 2;
            int l = self(self, lo, m), r = self(self, m, hi);
            tree.emplace_back(tree[l].val * tree[r].val, l, r);
        }
        return int(tree.size()) - 1;
    };
    auto descend = [&](auto &&self, int iNode, const Z &v) -> void {
        auto &n = tree[iNode];
        if (n.l < 0) {
            a[n.k].read(v);
            return;
        }
        for (int w : {n.l, n.r}) {
            Z m = v % tree[w].val;
            self(self, w, m);
        }
    };
    int top = build(build, i, j);
    require(root < tree[top].val, "limit");
    descend(descend, top, root);
}
static Z values(vector<Bin> &a, size_t i, size_t j) {
    return bulk(i, j, [&](size_t n) { return powi(a[n].q, a[n].cap); });
}
static void count(vector<Bin> &out, Z &g, I B, size_t countP) {
    vector<I> active(out.size());
    iota(active.begin(), active.end(), 0);
    size_t step = 0;
    while (g > 1) {
        require(!active.empty(), "unaccounted factor above bound");
        vector<Bin> a;
        a.reserve(active.size());
        double scale = 0;
        for (I k : active) {
            const double r = pow(double(B) / out[k].q, 0.835);
            scale += r * log2(out[k].q);
        }
        // Heuristic work allocation only. Any positive caps give the same certificate.
        double unit = (bits(g) * 1.07) / scale;
        U budget = 0;
        for (I k : active) {
            auto item = out[k];
            item.cap = I(max(1., min(24. * countP, round(unit * pow(double(B) / item.q, 0.835)))));
            item.add = 0;
            budget += U(item.cap) * bit_width(item.q);
            a.push_back(item);
        }
        cout << "PASS_START " << ++step << " bits " << bits(g) << " active " << a.size() << " goal "
             << budget << " cpu " << elapsed() << endl;
        constexpr U slice = U(1) << 26, small = U(1) << 20;
        size_t i = 0;
        while (i < a.size()) {
            size_t start = i;
            U wt = 0;
            vector<Chunk> parts;
            while (i < a.size() && wt < slice) {
                U e = 0;
                size_t lo = i;
                do {
                    e += U(a[i].cap) * bit_width(a[i].q);
                    ++i;
                } while (i < a.size() && e < small && i - lo < 32768);
                parts.push_back({lo, i, values(a, lo, i)});
                wt += e;
            }
            auto walk = [&](auto &&self, size_t l, size_t r, const Z &x) -> void {
                if (l + 1 == r) {
                    auto &f = parts[l];
                    Z z = x % f.value;
                    update(a, f.i, f.j, z);
                    return;
                }
                size_t m = (l + r) / 2;
                for (auto [b, c] : {pair(l, m), pair(m, r)}) {
                    if (b + 1 == c)
                        self(self, b, c, x);
                    else {
                        Z mod = bulk(b, c, [&](size_t j) -> const Z & { return parts[j].value; });
                        Z v = x % mod;
                        self(self, b, c, v);
                    }
                }
            };
            Z mod = bulk(0, parts.size(), [&](size_t j) -> const Z & { return parts[j].value; });
            Z v = g % mod;
            walk(walk, 0, parts.size(), v);
            Z extr = bulk(start, i, [&](size_t z) { return powi(a[z].q, a[z].add); });
            if (extr > 1) {
                Z quo, r;
                mpz_tdiv_qr(quo.get_mpz_t(), r.get_mpz_t(), g.get_mpz_t(), extr.get_mpz_t());
                require(r == 0, "not divisible");
                g.swap(quo);
            }
            if (g == 1)
                break;
        }
        size_t n = 0;
        U added = 0;
        for (size_t j = 0; j < a.size(); j++) {
            auto k = active[j];
            auto u = a[j].add;
            require(u <= a[j].cap && u <= numeric_limits<I>::max() - out[k].e, "overflow");
            out[k].e += u;
            added += u;
            if (u == a[j].cap)
                active[n++] = k;
        }
        active.resize(n);
        cout << "PASS_END " << step << " added " << added << " remain " << bits(g) << " saturated "
             << n << " cpu " << elapsed() << endl;
        require(added > 0, "nonunit residual");
    }
}
int main(int argc, char **argv) {
    require(argc >= 4, "tally B output_prefix pfile...");
    U b = stoull(argv[1]);
    require(17 <= b && b <= 1100000000, "B");
    I B = b;
    string base = argv[2];
    auto p = bases(argv + 3, argv + argc);
    size_t n = p.size();
    output(base + ".p64", p);
    vector<Bin> a;
    auto q = labels(B);
    a.reserve(q.size());
    for (auto v : q)
        a.push_back({v});
    cout << "INPUT B " << B << " bases " << n << " first " << p.front() << " last " << p.back()
         << " q " << a.size() << " cpu " << elapsed() << endl;
    Z g = bulk(0, n, [&](size_t j) -> Z {
        Z x = powi(p[j], 4);
        x += 1;
        x >>= 1;
        return x;
    });
    cout << "PRODUCT bits_odd " << bits(g) << " cpu " << elapsed() << endl;
    count(a, g, B, n);
    require(g == 1, "residual");
    vector<I> e;
    size_t used = 0;
    U total = 0;
    for (auto v : a) {
        e.push_back(v.e);
        if (!v.e)
            continue;
        used++;
        total += v.e;
    }
    output(base + ".e32", e);
    Z D = bulk(0, a.size(), [&](size_t j) -> U { return U(e[j]) + 1; });
    D *= n + 1;
    cout << "ACCOUNTING_ONLY (bases not tested for primality here)" << endl;
    cout << "TOTAL n " << n << " labels_used " << used << " shape_total " << total
         << " divisor_bits " << bits(D) << " gap " << int64_t(n) - int64_t(bits(D)) << " cpu "
         << elapsed() << endl;
}
