#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cmath>
#include <vector>
#include <string>
#include <algorithm>
#include <chrono>

static inline __int128 parse_i128(const char* s) {
    __int128 v = 0;
    int neg = 0;
    if (*s == '-') { neg = 1; s++; }
    else if (*s == '+') { s++; }
    for (; *s; ++s) {
        if (*s < '0' || *s > '9') break;
        v = v * 10 + (*s - '0');
    }
    return neg ? -v : v;
}

static inline std::string to_str_i128(__int128 v) {
    if (v == 0) return "0";
    int neg = (v < 0);
    unsigned __int128 u = neg ? (unsigned __int128)(-(v + 1)) + 1 : (unsigned __int128)v;
    char buf[64];
    int pos = 0;
    while (u > 0) {
        buf[pos++] = (char)('0' + (int)(u % 10));
        u /= 10;
    }
    if (neg) buf[pos++] = '-';
    std::string out(buf, pos);
    std::reverse(out.begin(), out.end());
    return out;
}

static inline int bitlen_i128(__int128 v) {
    if (v == 0) return 0;
    unsigned __int128 u = (v < 0) ? (unsigned __int128)(-(v + 1)) + 1 : (unsigned __int128)v;
    uint64_t hi = (uint64_t)(u >> 64);
    uint64_t lo = (uint64_t)u;
    if (hi) return 64 + (64 - __builtin_clzll(hi));
    return 64 - __builtin_clzll(lo);
}

static inline __int128 abs_i128(__int128 v) {
    return v < 0 ? -v : v;
}

static inline __int128 round_ld_to_i128(long double x) {
    if (x == 0.0L) return 0;
    int neg = (x < 0.0L);
    long double ax = neg ? -x : x;
    if (ax < 0.5L) return 0;
    long double lim_63 = 9223372036854775808.0L; // 2^63
    if (ax < lim_63) {
        uint64_t v = (uint64_t)(ax + 0.5L);
        return neg ? -(__int128)v : (__int128)v;
    }
    // Extract high 64 bits and low bits
    long double p64 = 18446744073709551616.0L; // 2^64
    uint64_t hi = (uint64_t)floorl(ax / p64);
    long double rem = ax - (long double)hi * p64;
    uint64_t lo = (uint64_t)(rem + 0.5L);
    __int128 res = (((__int128)hi) << 64) + (__int128)lo;
    return neg ? -res : res;
}

int main(int argc, char** argv) {
    FILE* fin = fopen(argv[1], "r");
    int m, dim, has_target;
    if (fscanf(fin, "%d %d %d", &m, &dim, &has_target) != 3) return 1;

    std::vector<__int128> B((size_t)m * dim, 0);
    std::vector<char> buf(4096);
    __int128 LIM_122 = ((__int128)1) << 122;
    for (int i = 0; i < m; ++i) {
        for (int j = 0; j < dim; ++j) {
            if (fscanf(fin, "%4095s", buf.data()) != 1) return 1;
            __int128 v = parse_i128(buf.data());
            if (abs_i128(v) >= LIM_122) {
                fprintf(stderr, "OVERFLOW input at (%d,%d)\n", i, j);
                return 3;
            }
            B[(size_t)i * dim + j] = v;
        }
    }
    fclose(fin);

    auto t0 = std::chrono::steady_clock::now();
    std::vector<long double> Bstar((size_t)m * dim, 0.0L);
    std::vector<long double> mu((size_t)m * m, 0.0L);
    std::vector<long double> bnorm(m, 0.0L);
    std::vector<int> row_order(m);
    for (int i = 0; i < m; ++i) row_order[i] = i;
    int gs_upto = 0;

    // Sort initially by max abs entry ascending so tiny vectors sit at the front
    auto max_abs_row = [&](int r) {
        __int128 mx = 0;
        const __int128* br = &B[(size_t)r * dim];
        for (int t = 0; t < dim; ++t) {
            __int128 a = abs_i128(br[t]);
            if (a > mx) mx = a;
        }
        return mx;
    };
    std::vector<int> perm(m);
    std::vector<__int128> mxs(m);
    for (int i = 0; i < m; ++i) { perm[i] = i; mxs[i] = max_abs_row(i); }
    std::sort(perm.begin(), perm.end(), [&](int a, int b) { return mxs[a] < mxs[b]; });
    {
        std::vector<__int128> B2((size_t)m * dim);
        for (int i = 0; i < m; ++i) {
            std::copy(&B[(size_t)perm[i] * dim], &B[(size_t)(perm[i] + 1) * dim], &B2[(size_t)i * dim]);
        }
        B.swap(B2);
    }

    auto swap_rows = [&](int a, int b) {
        __int128* ra = &B[(size_t)a * dim];
        __int128* rb = &B[(size_t)b * dim];
        for (int t = 0; t < dim; ++t) std::swap(ra[t], rb[t]);
    };

    auto ensure_gs = [&](int target_k) {
        while (gs_upto <= target_k) {
            int i = gs_upto;
            const __int128* bi = &B[(size_t)i * dim];
            long double* vi = &Bstar[(size_t)i * dim];
            for (int t = 0; t < dim; ++t) vi[t] = (long double)bi[t];
            long double* mui = &mu[(size_t)i * m];
            for (int j = 0; j < i; ++j) {
                long double nj = bnorm[j];
                if (nj > 0.0L) {
                    const long double* bj = &Bstar[(size_t)j * dim];
                    long double dot = 0.0L;
                    for (int t = 0; t < dim; ++t) dot += vi[t] * bj[t];
                    long double mij = dot / nj;
                    mui[j] = mij;
                    for (int t = 0; t < dim; ++t) vi[t] -= mij * bj[t];
                } else {
                    mui[j] = 0.0L;
                }
            }
            long double nrm = 0.0L;
            for (int t = 0; t < dim; ++t) nrm += vi[t] * vi[t];
            bnorm[i] = nrm;
            gs_upto++;
        }
    };

    // Staged delta: 0.55 -> 0.75 -> 0.95 (fast convergence, avoids deep swap thrash)
    long double deltas[3] = {0.55L, 0.75L, 0.95L};
    int max_passes[3] = {1, 1, 0};
    int max_steps[3] = {50000, 25000, 0};
    for (int st = 0; st < 3; ++st) {
        long double delta = deltas[st];
        for (int pass = 0; pass < max_passes[st]; ++pass) {
            gs_upto = 0;
            ensure_gs(0);
            int swaps = 0;
            long long reds = 0;
            int k = 1;
            int steps = 0;
            while (k < m && steps < max_steps[st]) {
                steps++;
                ensure_gs(k);
                // Skip exact zero rows (push them? no, keep bnorm[k]==0 skipped safely)
                for (int sround = 0; sround < 8; ++sround) {
                    bool changed = false;
                    long double* muk = &mu[(size_t)k * m];
                    __int128* bk = &B[(size_t)k * dim];
                    for (int j = k - 1; j >= 0; --j) {
                        long double mval = muk[j];
                        if (fabsl(mval) <= 0.505L) continue;
                        long double lim = 1125899906842624.0L; // 2^50
                        long double qf = roundl(mval);
                        if (qf > lim) qf = lim;
                        if (qf < -lim) qf = -lim;
                        __int128 q = round_ld_to_i128(qf);
                        if (q == 0) continue;
                        const __int128* bj = &B[(size_t)j * dim];
                        for (int t = 0; t < dim; ++t) {
                            __int128 nv = bk[t] - q * bj[t];
                            if (abs_i128(nv) >= LIM_122) {
                                fprintf(stderr, "OVERFLOW during reduction at pass=%d k=%d j=%d\n", pass, k, j);
                                return 3;
                            }
                            bk[t] = nv;
                        }
                        long double qe = (long double)q;
                        muk[j] -= qe;
                        const long double* muj = &mu[(size_t)j * m];
                        for (int t = 0; t < j; ++t) muk[t] -= qe * muj[t];
                        changed = true;
                        reds++;
                    }
                    if (!changed) break;
                    gs_upto = k;
                    ensure_gs(k);
                }
                if (bnorm[k - 1] > 0.0L) {
                    long double mkk = mu[(size_t)k * m + (k - 1)];
                    if (bnorm[k] + mkk * mkk * bnorm[k - 1] < delta * bnorm[k - 1]) {
                        swap_rows(k, k - 1);
                        gs_upto = k - 1;
                        k = std::max(k - 1, 1);
                        swaps++;
                    } else {
                        k++;
                    }
                } else {
                    k++;
                }
                if (steps % 5000 == 0) {
                    int bkm = 0;
                    for (int t = 0; t < dim; ++t) {
                        int b = bitlen_i128(B[(size_t)k * dim + t]);
                        if (b > bkm) bkm = b;
                    }
                    double sc = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
                    fprintf(stderr, "  delta=%.2f pass=%d step=%d k=%d swaps=%d reds=%lld B[k]_bits=%d (%.2fs)\n",
                            (double)delta, pass, steps, k, swaps, reds, bkm, sc);
                    fflush(stderr);
                }
            }
            int max_b = 0;
            for (size_t idx = 0; idx < B.size(); ++idx) {
                int b = bitlen_i128(B[idx]);
                if (b > max_b) max_b = b;
            }
            double sc = std::chrono::duration<double>(std::chrono::steady_clock::now() - t0).count();
            long double mn_n = 1e300L, mx_n = 0.0L;
            for (int i = 0; i < m; ++i) {
                if (bnorm[i] > 0.0L) {
                    mn_n = std::min(mn_n, bnorm[i]);
                    mx_n = std::max(mx_n, bnorm[i]);
                }
            }
            fprintf(stderr, "delta=%.2f pass=%d (%.2fs): swaps=%d reds=%lld max_bits=%d min_norm=%.4f max_norm=%.4f\n",
                    (double)delta, pass, sc, swaps, reds, max_b, (double)sqrtl(mn_n), (double)sqrtl(mx_n));
            fflush(stderr);
            if (swaps == 0 && reds == 0) break;
        }
    }

    FILE* fout = fopen(argv[2], "w");
    fprintf(fout, "%d %d 0\n", m, dim);
    for (int i = 0; i < m; ++i) {
        const __int128* bi = &B[(size_t)i * dim];
        for (int j = 0; j < dim; ++j) {
            fprintf(fout, "%s%c", to_str_i128(bi[j]).c_str(), (j + 1 == dim) ? '\n' : ' ');
        }
    }
    fclose(fout);
    return 0;
}
