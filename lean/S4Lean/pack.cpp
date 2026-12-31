// Untrusted converter for the Lean checker.
// g++ -O3 -std=c++20 pack.cpp -lgmpxx -lgmp -o pack
// ./pack bases.p64 factors.rows selection.groups proof.bin
// All offsets are absolute zero-based little-endian u32 WORD addresses.
// Bases and primality certificates are supplied separately to Lean.
#include <gmpxx.h>
#include <algorithm>
#include <array>
#include <bit>
#include <charconv>
#include <cstdint>
#include <cstdio>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <tuple>
#include <vector>

namespace {
using I = std::uint32_t;
using U = std::uint64_t;
using Z = mpz_class;
using std::vector;
constexpr I flag = I(1) << 31, none = ~I(0), scale = 256, limit = 192;
constexpr I maxRows = 8000000, maxColumns = 8000000, maxOccurrences = 65000000;
static_assert(std::endian::native == std::endian::little && sizeof(unsigned long) == 8);
struct Row { I depth, color, incoming, childSlot, width, offset; };
struct Column { I label, degree, cost, mode, offset; };
struct Link { I index, slot; };
static_assert(sizeof(Row) == 24 && sizeof(Column) == 20 && sizeof(Link) == 8);
static_assert(4 + 7ULL * maxRows + 5ULL * maxColumns + 4ULL * maxOccurrences < none);

void need(bool passed, const char *why) {
    if (!passed) throw std::runtime_error(why);
}
template<class T> T get(std::ifstream &in) {
    T v{};
    need(bool(in.read(reinterpret_cast<char*>(&v), sizeof v)), "short binary input");
    return v;
}
U count(std::ifstream &in, U bytes) {
    auto n = in.tellg();
    need(n > 0 && U(n) % bytes == 0, "missing, empty or truncated file");
    in.seekg(0);
    need(bool(in), "seek");
    return U(n) / bytes;
}
Z power(const Z &x) {
    Z y;
    mpz_pow_ui(y.get_mpz_t(), x.get_mpz_t(), scale);
    return y;
}
Z choose(I d, I k) {
    Z y;
    mpz_bin_uiui(y.get_mpz_t(), d, k);
    return y;
}
I bits(const Z &x) {
    need(x > 0, "zero bit length argument");
    return I(mpz_sizeinbase(x.get_mpz_t(), 2));
}
// As in the basic column of the paper, no variance estimate and no floating point.
I central(I d) {
    Z x = power(choose(d, d / 2));
    I c = d * scale + 1 - bits(x);
    need((Z(1) << (scale * d)) <= (x << c), "central bound");
    return c;
}
I uniform(I d) {
    Z x = power(Z(d) + 1);
    I c = bits(x - 1);
    need(x <= (Z(1) << c), "uniform bound");
    return c;
}
I binomial(I d) {
    Z sum = 0;
    for (I i = 0; i <= d; ++i) {
        Z b = choose(d, i);
        sum += b * (bits(power(b)) - 1);
    }
    Z floor = sum >> d;
    need(floor >= 0 && floor <= d * scale, "binomial range");
    I c = d * scale - I(floor.get_ui());
    need((Z(d * scale) << d) <= (Z(c) << d) + sum, "binomial bound");
    return c;
}

struct Pack {
    vector<Row> rows;
    vector<Column> cols;
    vector<Link> forward, reverse;
    vector<I> roots;
    I g = 0;

    // The sorted terms preserve repeated labels on the same row separately.
    void read(const char *bp, const char *fp, const char *gp) {
        std::ifstream bases(bp, std::ios::binary | std::ios::ate);
        std::ifstream factors(fp, std::ios::binary | std::ios::ate);
        U n = count(bases, 8), odd = count(factors, 4);
        need(n <= maxRows && odd <= maxOccurrences - n, "input size limit");
        vector<U> terms;
        terms.reserve(odd + n);
        rows.reserve(n);
        U prev = 1;
        for (I i = 0; i < n; ++i) {
            U x = get<U>(bases);
            need(x > prev && (x & 1) && x <= (U(1) << 50), "base order or range");
            prev = x;
            rows.push_back({0,none,0,0,0,I(terms.size())});
            terms.push_back((U(2) << 32) | i);
            Z product = 2, z;
            for (I k = 0;; ++k) {
                need(k < 50, "too many row entries");
                I v = get<I>(factors), q = v & (flag - 1);
                need(q >= 3 && (q & 1), "invalid odd label");
                product *= q;
                terms.push_back((U(q) << 32) | i);
                if (v & flag) break;
            }
            mpz_ui_pow_ui(z.get_mpz_t(), x, 4);
            need(z + 1 == product, "incorrect row product");
        }
        need(terms.size() == odd + n, "trailing terms");
        std::sort(terms.begin(), terms.end());
        groups(gp, terms);
        I next = 0;
        for (I first = 0; first < terms.size();) {
            I q = I(terms[first] >> 32), end = first + 1;
            while (end < terms.size() && (terms[end] >> 32) == q) ++end;
            if (next < g && cols[next].label == q) ++next;
            else {
                need(cols.size() < maxColumns, "column limit");
                cols.push_back({q,end-first,0,0,first});
            }
            first = end;
        }
        need(next == g && cols[g].label == 2 && cols[g].degree == n, "column split");
        forward.resize(terms.size());
        reverse.reserve(terms.size());
        for (I j = 0; j < cols.size(); ++j) {
            Column &c = cols[j];
            I start = c.offset;
            c.offset = I(reverse.size());
            for (I k = 0; k < c.degree; ++k) {
                I i = I(terms[start+k]);
                Row &r = rows[i];
                reverse.push_back({i,r.width});
                forward[r.offset + r.width++] = {j,k};
            }
        }
        need(forward.size() == reverse.size(), "edge totals");
    }

    // The text file lists full supports, in increasing label and row order.
    void groups(const char *path, const vector<U> &terms) {
        std::ifstream in(path);
        need(bool(in), "cannot open groups");
        std::string s;
        I at = 0;
        while (std::getline(in, s)) {
            const char *p = s.data(), *end = p + s.size();
            auto number = [&]() {
                I v = 0;
                auto [last,ec] = std::from_chars(p, end, v);
                need(ec == std::errc(), "bad group integer");
                p = last;
                return v;
            };
            I q = number();
            need(q > 2 && (cols.empty() || cols.back().label < q), "group order");
            while (at < terms.size() && (terms[at] >> 32) < q) ++at;
            I first = at;
            while (p < end) {
                need(*p++ == ' ' && at - first < 32, "group syntax or width");
                I i = number();
                need(at < terms.size() && terms[at] == ((U(q) << 32) | i), "group support");
                need(first == at || I(terms[at-1]) < i, "duplicate selected row");
                ++at;
            }
            need(at - first >= 2 && (at == terms.size() || (terms[at] >> 32) > q),
                 "short or incomplete group");
            need(cols.size() < maxColumns, "column limit");
            cols.push_back({q,at-first,0,2,first});
        }
        need(in.eof() && !in.bad(), "group read");
        g = I(cols.size());
    }

    // Traverse each component starting at its least row. Keep isolated roots.
    void orient() {
        vector<bool> visited(g);
        vector<I> queue;
        I groupsSeen = 0, children = 0, largest = 0;
        for (I start = 0; start < rows.size(); ++start) {
            if (rows[start].color != none) continue;
            rows[start].color = start;
            rows[start].incoming = I(roots.size());
            roots.push_back(start);
            queue.clear();
            queue.push_back(start);
            for (I at = 0; at < queue.size(); ++at) {
                I i = queue[at];
                const Row &parent = rows[i];
                for (I slot = 0; slot < parent.width; ++slot) {
                    Link link = forward[parent.offset + slot];
                    I j = link.index;
                    if (j >= g || visited[j]) continue;
                    visited[j] = true;
                    ++groupsSeen;
                    const Column &c = cols[j];
                    Link *list = reverse.data() + c.offset;
                    std::swap(list[0], list[link.slot]);
                    need(list[0].index == i, "orientation");
                    for (I k = 1; k < c.degree; ++k) {
                        I child = list[k].index;
                        Row &r = rows[child];
                        need(r.color == none, "cycle in selected columns");
                        r.depth = parent.depth + 1;
                        r.color = start;
                        r.incoming = j; // root count added after traversal
                        r.childSlot = k;
                        queue.push_back(child);
                        ++children;
                    }
                }
            }
            largest = std::max(largest, I(queue.size()));
        }
        need(groupsSeen == g && children + roots.size() == rows.size(), "forest coverage");
        for (Row &r : rows) if (r.childSlot) r.incoming += I(roots.size());
        std::cout << "rows " << rows.size() << " roots " << roots.size()
                  << " selected " << g << " unselected " << cols.size()-g
                  << " largest " << largest << " occurrences " << forward.size() << '\n';
    }

    // Sort the reverse list of every binomial column by strictly increasing
    // root row number. Repair the forward slots after all permutations.
    void price() {
        std::array<I, limit+1> centralCache{}, binCache{}, uniformCache{};
        std::array<U,3> costs{}, counts{};
        for (I j = 0; j < cols.size(); ++j) {
            Column &c = cols[j];
            I d = c.degree;
            Link *list = reverse.data() + c.offset;
            if (j < g) {
                if (!centralCache[d]) centralCache[d] = central(d);
                c.cost = centralCache[d];
            } else {
                if (d <= limit) {
                    if (!uniformCache[d]) uniformCache[d] = uniform(d);
                    c.cost = uniformCache[d];
                } else c.cost = uniform(d);
                if (c.label != 2 && 2 <= d && d <= limit) {
                    std::sort(list, list + d, [&](Link a, Link b) {
                        return std::tie(rows[a.index].color, a.index, a.slot) <
                               std::tie(rows[b.index].color, b.index, b.slot);
                    });
                    bool distinct = true;
                    for (I k = 1; k < d; ++k)
                        distinct &= rows[list[k-1].index].color < rows[list[k].index].color;
                    if (distinct) {
                        if (!binCache[d]) binCache[d] = binomial(d);
                        if (binCache[d] <= c.cost) {
                            c.mode = 1;
                            c.cost = binCache[d];
                        }
                    }
                }
            }
            costs[c.mode] += c.cost;
            ++counts[c.mode];
            for (I k = 0; k < d; ++k) {
                const auto [i,slot] = list[k];
                Link &l = forward[rows[i].offset + slot];
                need(l.index == j, "inconsistent forward link");
                l.slot = k;
            }
        }
        std::int64_t gap = std::int64_t(rows.size())*scale -
            std::int64_t(costs[0] + costs[1] + costs[2]);
        std::cout << "central " << costs[2] << " binomial " << costs[1]
                  << " uniform " << costs[0] << " T0 " << gap << " binomial_columns "
                  << counts[1] << " uniform_columns " << counts[0] << '\n';
        // A small fixture is allowed to have a nonpositive budget.
        if (rows.size() == 3515085)
            need(roots.size() == 1316435 && g == 1004374 && cols.size() == 1754380 &&
                 forward.size() == 35897754 && costs[2] == 336145982 &&
                 costs[1] == 518836248 && costs[0] == 33572924 && gap == 11306606,
                 "expected basic integer totals");
    }

    void save(const char *path) {
        I n = I(rows.size()), r = I(roots.size()), u = I(cols.size()) - g;
        I header[] = {n,r,g,u};
        I f = 4 + 6*n + r + 5*(g+u), b = f + 2*I(forward.size());
        for (Row &row : rows) row.offset = f + 2*row.offset;
        for (Column &col : cols) col.offset = b + 2*col.offset;
        std::FILE *out = std::fopen(path, "wbx");
        need(out != nullptr, "output exists or cannot be opened");
        auto put = [out](const auto *p, std::size_t count) {
            return std::fwrite(p, sizeof(*p), count, out) == count;
        };
        bool ok = put(header, 4) && put(rows.data(), n) && put(roots.data(), r) &&
                  put(cols.data(), g+u) && put(forward.data(), forward.size()) &&
                  put(reverse.data(), reverse.size());
        if (std::fclose(out) != 0 || !ok) {
            std::remove(path);
            throw std::runtime_error("output write");
        }
        std::cout << "bytes " << 4ULL*(b + 2*reverse.size())
                  << " (packed only, not a Lean proof)\n";
    }
};
}

int main(int argc, char **argv) {
    try {
        need(argc == 5, "usage: pack bases.p64 factors.rows selection.groups proof.bin");
        Pack p;
        p.read(argv[1], argv[2], argv[3]);
        p.orient();
        p.price();
        p.save(argv[4]);
        return 0;
    } catch (const std::exception &e) {
        std::cerr << "pack: " << e.what() << '\n';
        return 1;
    }
}
