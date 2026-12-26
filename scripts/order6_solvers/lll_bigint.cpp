#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <cmath>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>

// Exact arbitrary-precision signed integer in base 2^30 (little-endian magnitude + sign).
static constexpr uint32_t BASE = 1u << 30;
static constexpr uint32_t MASK = BASE - 1u;

struct BigInt {
    int sgn = 0; // -1, 0, +1
    std::vector<uint32_t> d;

    void trim() {
        while (!d.empty() && d.back() == 0) d.pop_back();
        if (d.empty()) sgn = 0;
    }

    static BigInt from_i64(int64_t x) {
        BigInt r;
        if (x == 0) return r;
        uint64_t u;
        if (x < 0) { r.sgn = -1; u = (uint64_t)(-(x + 1)) + 1; }
        else { r.sgn = 1; u = (uint64_t)x; }
        while (u) { r.d.push_back((uint32_t)(u & MASK)); u >>= 30; }
        return r;
    }

    static BigInt from_str(const char* s) {
        BigInt r;
        int neg = 0;
        if (*s == '-') { neg = 1; s++; }
        else if (*s == '+') { s++; }
        for (; *s; ++s) {
            if (*s < '0' || *s > '9') break;
            uint32_t dig = (uint32_t)(*s - '0');
            uint64_t carry = dig;
            for (size_t i = 0; i < r.d.size(); ++i) {
                uint64_t cur = (uint64_t)r.d[i] * 10 + carry;
                r.d[i] = (uint32_t)(cur & MASK);
                carry = cur >> 30;
            }
            while (carry) { r.d.push_back((uint32_t)(carry & MASK)); carry >>= 30; }
        }
        r.sgn = r.d.empty() ? 0 : (neg ? -1 : 1);
        return r;
    }

    std::string to_str() const {
        if (sgn == 0) return "0";
        std::vector<uint32_t> tmp = d;
        std::string out;
        while (!tmp.empty()) {
            uint64_t rem = 0;
            for (int i = (int)tmp.size() - 1; i >= 0; --i) {
                uint64_t cur = (rem << 30) | tmp[i];
                tmp[i] = (uint32_t)(cur / 1000000000ULL);
                rem = cur % 1000000000ULL;
            }
            while (!tmp.empty() && tmp.back() == 0) tmp.pop_back();
            char buf[16];
            if (tmp.empty()) snprintf(buf, sizeof(buf), "%u", (unsigned)rem);
            else snprintf(buf, sizeof(buf), "%09u", (unsigned)rem);
            std::string part(buf);
            std::reverse(part.begin(), part.end());
            out += part;
        }
        if (sgn < 0) out.push_back('-');
        std::reverse(out.begin(), out.end());
        return out;
    }

    long double to_f128() const {
        if (sgn == 0) return 0.0L;
        long double r = 0.0L;
        long double base_q = 1073741824.0L; // 2^30
        int n = (int)d.size();
        int lo = std::max(0, n - 4); // 120 bits > 64 bits mantissa
        for (int i = n - 1; i >= lo; --i) r = r * base_q + (long double)d[i];
        for (int i = 0; i < lo; ++i) r *= base_q;
        return sgn < 0 ? -r : r;
    }

    static int cmp_abs(const BigInt& a, const BigInt& b) {
        if (a.d.size() != b.d.size()) return a.d.size() < b.d.size() ? -1 : 1;
        for (int i = (int)a.d.size() - 1; i >= 0; --i) {
            if (a.d[i] != b.d[i]) return a.d[i] < b.d[i] ? -1 : 1;
        }
        return 0;
    }

    static void add_abs_into(BigInt& out, const BigInt& a, const BigInt& b) {
        size_t n = std::max(a.d.size(), b.d.size());
        out.d.assign(n + 1, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < n; ++i) {
            uint64_t s = carry + (i < a.d.size() ? a.d[i] : 0) + (i < b.d.size() ? b.d[i] : 0);
            out.d[i] = (uint32_t)(s & MASK);
            carry = s >> 30;
        }
        out.d[n] = (uint32_t)carry;
        out.trim();
    }

    static void sub_abs_into(BigInt& out, const BigInt& a, const BigInt& b) {
        // assumes |a| >= |b|
        size_t n = a.d.size();
        out.d.assign(n, 0);
        int64_t borrow = 0;
        for (size_t i = 0; i < n; ++i) {
            int64_t s = (int64_t)a.d[i] - (i < b.d.size() ? (int64_t)b.d[i] : 0) - borrow;
            if (s < 0) { s += (int64_t)BASE; borrow = 1; }
            else borrow = 0;
            out.d[i] = (uint32_t)s;
        }
        out.trim();
    }

    static BigInt add(const BigInt& a, const BigInt& b) {
        if (a.sgn == 0) return b;
        if (b.sgn == 0) return a;
        BigInt out;
        if (a.sgn == b.sgn) {
            add_abs_into(out, a, b);
            out.sgn = a.sgn;
        } else {
            int c = cmp_abs(a, b);
            if (c == 0) return out;
            if (c > 0) { sub_abs_into(out, a, b); out.sgn = a.sgn; }
            else { sub_abs_into(out, b, a); out.sgn = b.sgn; }
        }
        out.trim();
        return out;
    }

    static BigInt mul_u32(const BigInt& a, uint32_t k) {
        if (a.sgn == 0 || k == 0) return BigInt();
        BigInt out;
        out.d.resize(a.d.size() + 2, 0);
        uint64_t carry = 0;
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t cur = (uint64_t)a.d[i] * k + carry;
            out.d[i] = (uint32_t)(cur & MASK);
            carry = cur >> 30;
        }
        size_t idx = a.d.size();
        while (carry) { out.d[idx++] = (uint32_t)(carry & MASK); carry >>= 30; }
        out.sgn = a.sgn;
        out.trim();
        return out;
    }

    static BigInt mul(const BigInt& a, const BigInt& b) {
        if (a.sgn == 0 || b.sgn == 0) return BigInt();
        BigInt out;
        out.d.assign(a.d.size() + b.d.size() + 1, 0);
        for (size_t i = 0; i < a.d.size(); ++i) {
            uint64_t carry = 0;
            uint64_t ai = a.d[i];
            if (!ai) continue;
            for (size_t j = 0; j < b.d.size(); ++j) {
                uint64_t cur = (uint64_t)out.d[i + j] + ai * b.d[j] + carry;
                out.d[i + j] = (uint32_t)(cur & MASK);
                carry = cur >> 30;
            }
            size_t idx = i + b.d.size();
            while (carry) {
                uint64_t cur = (uint64_t)out.d[idx] + carry;
                out.d[idx] = (uint32_t)(cur & MASK);
                carry = cur >> 30;
                idx++;
            }
        }
        out.sgn = a.sgn * b.sgn;
        out.trim();
        return out;
    }

    static BigInt from_f128_round(long double x) {
        if (x == 0.0L) return BigInt();
        int neg = (x < 0.0L);
        long double ax = neg ? -x : x;
        if (ax < 0.5L) return BigInt();
        long double base_q = 1073741824.0L;
        std::vector<uint32_t> limbs;
        long double p = 1.0L;
        int n = 1;
        while (ax >= p * base_q) { p *= base_q; n++; }
        limbs.assign(n, 0);
        long double rem = ax;
        for (int i = n - 1; i >= 0; --i) {
            long double q = floorl(rem / p);
            if (q >= base_q) q = base_q - 1.0L;
            limbs[i] = (uint32_t)q;
            rem -= q * p;
            p /= base_q;
        }
        BigInt r;
        r.d = limbs;
        r.sgn = 1;
        r.trim();
        if (rem >= 0.5L) {
            r = BigInt::add(r, BigInt::from_i64(1));
        }
        if (r.sgn != 0 && neg) r.sgn = -1;
        return r;
    }

    static BigInt neg(BigInt a) {
        if (a.sgn != 0) a.sgn = -a.sgn;
        return a;
    }

    int64_t to_i64() const {
        if (sgn == 0) return 0;
        uint64_t u = 0;
        for (int i = (int)d.size() - 1; i >= 0; --i) u = (u << 30) | d[i];
        return sgn < 0 ? -(int64_t)u : (int64_t)u;
    }

    int bitlen() const {
        if (sgn == 0) return 0;
        uint32_t top = d.back();
        int b = 32 - __builtin_clz(top);
        return (int)(d.size() - 1) * 30 + b;
    }
};

// Fast path: add q * B[j] to B[k] using BigInt (when q fits int64 or general BigInt)
static inline void row_sub_mul(std::vector<BigInt>& bk, const std::vector<BigInt>& bj, const BigInt& q) {
    if (q.sgn == 0) return;
    BigInt nq = BigInt::neg(q);
    size_t dim = bk.size();
    if (nq.d.size() == 1) {
        uint32_t mag = nq.d[0];
        int s = nq.sgn;
        for (size_t t = 0; t < dim; ++t) {
            if (bj[t].sgn == 0) continue;
            BigInt prod = BigInt::mul_u32(bj[t], mag);
            prod.sgn *= s;
            bk[t] = BigInt::add(bk[t], prod);
        }
    } else {
        for (size_t t = 0; t < dim; ++t) {
            if (bj[t].sgn == 0) continue;
            BigInt prod = BigInt::mul(bj[t], nq);
            bk[t] = BigInt::add(bk[t], prod);
        }
    }
}

int main(int argc, char** argv) {
    // Usage: lll_bigint <input.txt> <output.txt> [delta_num=99]
    // Input text format:
    //   m dim has_target
    //   m rows of dim decimal integers (basis)
    //   (optional if has_target==1): dim decimal integers (target)
    FILE* fin = fopen(argv[1], "r");
    int m, dim, has_target;
    if (fscanf(fin, "%d %d %d", &m, &dim, &has_target) != 3) return 1;
    int delta_num = (argc >= 4) ? atoi(argv[3]) : 99;
    long double delta = (long double)delta_num / 100.0L;

    std::vector<std::vector<BigInt>> B(m, std::vector<BigInt>(dim));
    std::vector<std::vector<long double>> Bf(m, std::vector<long double>(dim));
    char buf[4096];
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < dim; ++j) {
            if (fscanf(fin, "%4095s", buf) != 1) return 1;
            B[i][j] = BigInt::from_str(buf);
            Bf[i][j] = B[i][j].to_f128();
        }
    }
    std::vector<BigInt> target;
    std::vector<long double> target_f;
    if (has_target) {
        target.resize(dim);
        target_f.resize(dim);
        for (int j = 0; j < dim; ++j) {
            if (fscanf(fin, "%4095s", buf) != 1) return 1;
            target[j] = BigInt::from_str(buf);
            target_f[j] = target[j].to_f128();
        }
    }
    fclose(fin);

    auto t0 = std::chrono::steady_clock::now();
    std::vector<std::vector<long double>> Bstar(m, std::vector<long double>(dim, 0.0L));
    std::vector<std::vector<long double>> mu(m, std::vector<long double>(m, 0.0L));
    std::vector<long double> bnorm(m, 0.0L);
    int gs_upto = 0;

    auto ensure_gs = [&](int target_k) {
        while (gs_upto <= target_k) {
            int i = gs_upto;
            // Re-sync Bf[i] from exact BigInt B[i] to eliminate drift
            for (int t = 0; t < dim; ++t) Bf[i][t] = B[i][t].to_f128();
            std::vector<long double> vi = Bf[i];
            for (int j = 0; j < i; ++j) {
                long double nj = bnorm[j];
                if (nj > 0.0L) {
                    long double dot = 0.0L;
                    const long double* bj = Bstar[j].data();
                    for (int t = 0; t < dim; ++t) dot += vi[t] * bj[t]; // MGS!
                    long double mij = dot / nj;
                    mu[i][j] = mij;
                    for (int t = 0; t < dim; ++t) vi[t] -= mij * bj[t];
                } else {
                    mu[i][j] = 0.0L;
                }
            }
            Bstar[i] = std::move(vi);
            long double nrm = 0.0L;
            for (int t = 0; t < dim; ++t) nrm += Bstar[i][t] * Bstar[i][t];
            bnorm[i] = nrm;
            gs_upto++;
        }
    };

    int max_passes = 20;
    for (int pass = 0; pass < max_passes; ++pass) {
        gs_upto = 0;
        ensure_gs(0);
        int swaps = 0;
        int reductions = 0;
        int k = 1;
        int steps = 0;
        while (k < m) {
            steps++;
            if (steps % 200 == 0) {
                int mb = 0;
                for (int t = 0; t < dim; ++t) mb = std::max(mb, B[k][t].bitlen());
                double sc = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                fprintf(stderr, "  pass=%d step=%d k=%d swaps=%d reds=%d B[k]_bits=%d (%.2fs)\n",
                        pass, steps, k, swaps, reductions, mb, sc);
                fflush(stderr);
            }
            ensure_gs(k);
            // Repeat size-reduction on row k until all |mu[k][j]| <= 0.501
            for (int sround = 0; sround < 16; ++sround) {
                bool changed = false;
                for (int j = k - 1; j >= 0; --j) {
                    long double mval = mu[k][j];
                    if (fabsl(mval) <= 0.501L) continue;
                    // Clamp q step to 2^50 so long double stays exact
                    long double lim = 1125899906842624.0L; // 2^50
                    long double qf = roundl(mval);
                    if (qf > lim) qf = lim;
                    if (qf < -lim) qf = -lim;
                    BigInt qb = BigInt::from_f128_round(qf);
                    if (qb.sgn == 0) continue;
                    row_sub_mul(B[k], B[j], qb);
                    long double q_exact = qb.to_f128();
                    mu[k][j] -= q_exact;
                    for (int t = 0; t < j; ++t) mu[k][t] -= q_exact * mu[j][t];
                    changed = true;
                    reductions++;
                }
                if (!changed) break;
                gs_upto = k;
                ensure_gs(k);
            }
            if (bnorm[k] + mu[k][k - 1] * mu[k][k - 1] * bnorm[k - 1] < delta * bnorm[k - 1]) {
                std::swap(B[k], B[k - 1]);
                std::swap(Bf[k], Bf[k - 1]);
                gs_upto = k - 1;
                k = std::max(k - 1, 1);
                swaps++;
            } else {
                k++;
            }
        }
        int max_bits = 0;
        for (int i = 0; i < m; ++i)
            for (int j = 0; j < dim; ++j)
                max_bits = std::max(max_bits, B[i][j].bitlen());
        double sec = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
        fprintf(stderr, "LLL pass %d (%.2fs): swaps=%d reds=%d max_bits=%d min_norm=%.4f max_norm=%.4f\n",
                pass, sec, swaps, reductions, max_bits,
                (double)sqrtl(*std::min_element(bnorm.begin(), bnorm.end())),
                (double)sqrtl(*std::max_element(bnorm.begin(), bnorm.end())));
        if (swaps == 0 && reductions == 0) break;
    }

    // Babai nearest-plane reduction of target (multi-pass until exact convergence!)
    if (has_target) {
        gs_upto = 0;
        ensure_gs(m - 1);
        for (int bp = 0; bp < 24; ++bp) {
            bool any = false;
            for (int i = m - 1; i >= 0; --i) {
                long double ni = bnorm[i];
                if (ni <= 0.0L) continue;
                long double dot = 0.0L;
                const long double* bi_star = Bstar[i].data();
                for (int t = 0; t < dim; ++t) dot += target[t].to_f128() * bi_star[t];
                long double qf = roundl(dot / ni);
                if (fabsl(qf) < 0.5L) continue;
                long double lim = 1125899906842624.0L;
                if (qf > lim) qf = lim;
                if (qf < -lim) qf = -lim;
                BigInt qb = BigInt::from_f128_round(qf);
                if (qb.sgn == 0) continue;
                row_sub_mul(target, B[i], qb);
                any = true;
            }
            if (!any) break;
        }
        int tbits = 0;
        for (int j = 0; j < dim; ++j) tbits = std::max(tbits, target[j].bitlen());
        fprintf(stderr, "Babai done: target max_bits=%d\n", tbits);
    }

    FILE* fout = fopen(argv[2], "w");
    fprintf(fout, "%d %d %d\n", m, dim, has_target);
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < dim; ++j) {
            fprintf(fout, "%s%c", B[i][j].to_str().c_str(), (j + 1 == dim) ? '\n' : ' ');
        }
    }
    if (has_target) {
        for (int j = 0; j < dim; ++j) {
            fprintf(fout, "%s%c", target[j].to_str().c_str(), (j + 1 == dim) ? '\n' : ' ');
        }
    }
    fclose(fout);
    return 0;
}
