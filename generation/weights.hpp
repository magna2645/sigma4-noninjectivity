// Integer upper bounds for the coordinate costs in README.md.
// Included from trial.cpp only when -DWEIGHTED is requested.
#ifndef WEIGHT_LIMIT
#define WEIGHT_LIMIT 192
#endif
#ifndef WEIGHT_CUT
#define WEIGHT_CUT 1000000
#endif
#ifndef WEIGHT_SCALE
#define WEIGHT_SCALE 256
#endif
namespace cost {
constexpr Word cut = WEIGHT_CUT, limit = WEIGHT_LIMIT, scale = WEIGHT_SCALE;
static_assert(cut >= 17 && limit >= 2 && limit <= 1024 && scale >= 1 && scale <= 4096);
static Word power(Word x, Word n, Word m) {
    Word v = 1;
    while (n) {
        if (n & 1)
            v = __uint128_t(v) * x % m;
        n >>= 1;
        x = __uint128_t(x) * x % m;
    }
    return v;
}
static bool simple(const vector<Word> &p, Word q) {
    const Word Q = q * q;
    // Lift a root a of order eight. The inverse of 4 mod q is (3q+1)/4.
    Word a = 0;
    for (Word u = 2; u < q; u++) {
        a = power(u, (q - 1) / 8, q);
        if (power(a, 4, q) == q - 1)
            break;
    }
    valid(power(a, 4, q) == q - 1, "root");
    Word t = (power(a, 4, Q) + 1) / q, k = (t * a % q) * ((3 * q + 1) / 4) % q;
    Word x = a + k * q, y = power(x, 3, Q);
    const array<Word, 4> v = {x, Q - x, y, Q - y};
    // Verify the four supplied roots. Distinct modulo q, hence complete by the simple-root
    // property.
    for (size_t i = 0; i < 4; ++i) {
        valid(v[i] > 0 && v[i] < Q && power(v[i], 4, Q) == Q - 1, "lift");
        for (size_t j = 0; j < i; ++j)
            valid(v[i] % q != v[j] % q, "duplicate residue");
    }
    for (auto z : v)
        for (Word w = z; w <= p.back(); w += Q)
            if (binary_search(p.begin(), p.end(), w))
                return false;
    return true;
}
static Word uniform(Word d) {
    if (!d)
        return 0;
    Big w;
    mpz_ui_pow_ui(w.get_mpz_t(), d + 1, scale);
    --w;
    return length(w);
}
static Word binary(Word d) {
    Big u = 0, a, x;
    for (Word j = 0; j <= d; ++j) {
        mpz_bin_uiui(a.get_mpz_t(), d, j);
        mpz_pow_ui(x.get_mpz_t(), a.get_mpz_t(), scale);
        u += a * (length(x) - 1);
    }
    u >>= d;
    valid(u >= 0 && u <= scale * d, "cost");
    return min(uniform(d), scale * d - u.get_ui());
}
static bool weigh(const vector<Word> &p, const vector<Num> &q, const vector<Num> &e) {
    const Word n = p.size();
    valid(n <= 50000000, "count limit");
    vector<Word> costs(limit + 1);
    for (Word d = 2; d <= limit; ++d)
        costs[d] = binary(d);
    Word used = 0, miss = 0, total = uniform(n);
    for (size_t j = 0; j < e.size(); j++) {
        Word d = e[j];
        if (!d)
            continue;
        if (q[j] >= cut && d >= 2 && d <= limit) {
            if (simple(p, q[j])) {
                ++used;
                total += costs[d];
                continue;
            }
            ++miss;
        }
        total += uniform(d);
    }
    // Bounds previously checked: sum of odd exponents <= 200 n.
    // For d >= 1, uniform(d) <= d*scale and n*201*scale fits int64_t.
    auto T = int64_t(n * scale) - int64_t(total);
    cout << "WEIGHTS scale " << scale << " limit " << limit << " cut " << cut << " binomial "
         << used << " repeated " << miss << " total " << total << " T " << T << " cpu " << cpu()
         << endl;
    return T > 0;
}
} // namespace cost
