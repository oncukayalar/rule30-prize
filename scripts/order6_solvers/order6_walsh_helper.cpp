
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <thread>
#include <algorithm>
#include <chrono>

static inline int poppar(uint32_t x) {
    return __builtin_parity(x);
}

static inline uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e > 0) {
        if (e & 1) r = (uint64_t)((__uint128_t)r * a % m);
        a = (uint64_t)((__uint128_t)a * a % m);
        e >>= 1;
    }
    return r;
}

int main(int argc, char** argv) {
    // mode: 0 = primal (A * X = [rhs | -A_free]), 1 = dual (A^T[:, !=row0] * Y = [-A^T[:, row0] | -A^T_free])
    int mode = atoi(argv[1]);
    FILE* fin = fopen(argv[2], "rb");
    int n_rows, n_vars, row0, rhs_val0;
    if (fread(&n_rows, 4, 1, fin) != 1) return 1;
    if (fread(&n_vars, 4, 1, fin) != 1) return 1;
    if (fread(&row0, 4, 1, fin) != 1) return 1;
    if (fread(&rhs_val0, 4, 1, fin) != 1) return 1;
    std::vector<int> masks(n_rows);
    if (fread(masks.data(), 4, n_rows, fin) != (size_t)n_rows) return 1;
    std::vector<std::vector<int>> pos_v(n_vars), neg_v(n_vars);
    for (int u = 0; u < n_vars; ++u) {
        int np, nn;
        if (fread(&np, 4, 1, fin) != 1) return 1;
        if (fread(&nn, 4, 1, fin) != 1) return 1;
        pos_v[u].resize(np);
        neg_v[u].resize(nn);
        if (np > 0 && fread(pos_v[u].data(), 4, np, fin) != (size_t)np) return 1;
        if (nn > 0 && fread(neg_v[u].data(), 4, nn, fin) != (size_t)nn) return 1;
    }
    int n_primes;
    if (fread(&n_primes, 4, 1, fin) != 1) return 1;
    std::vector<int> primes(n_primes);
    if (fread(primes.data(), 4, n_primes, fin) != (size_t)n_primes) return 1;
    int n_col_order;
    if (fread(&n_col_order, 4, 1, fin) != 1) return 1;
    std::vector<int> col_order(n_col_order);
    if (n_col_order > 0 && fread(col_order.data(), 4, n_col_order, fin) != (size_t)n_col_order) return 1;
    fclose(fin);

    auto t0 = std::chrono::steady_clock::now();
    // Build matrix M_src (MR x MC)
    int MR = (mode == 0) ? n_rows : n_vars;
    int MC = (mode == 0) ? n_vars : (n_rows - 1);
    std::vector<int> dual_map;
    if (mode == 1) {
        dual_map.reserve(n_rows - 1);
        for (int i = 0; i < n_rows; ++i) if (i != row0) dual_map.push_back(i);
    }
    std::vector<int> A_raw(n_rows * n_vars, 0);
    for (int i = 0; i < n_rows; ++i) {
        uint32_t msk = (uint32_t)masks[i];
        int* row = &A_raw[i * n_vars];
        for (int u = 0; u < n_vars; ++u) {
            int s = 0;
            for (int v : pos_v[u]) s += poppar(v & msk) ? -1 : 1;
            for (int v : neg_v[u]) s -= poppar(v & msk) ? -1 : 1;
            row[u] = s;
        }
    }

    std::vector<int> M_src(MR * MC, 0);
    std::vector<int> rhs_vec(MR, 0);
    if (mode == 0) {
        M_src = A_raw;
        rhs_vec[row0] = rhs_val0;
    } else {
        for (int u = 0; u < n_vars; ++u) {
            rhs_vec[u] = -A_raw[row0 * n_vars + u];
            for (int c = 0; c < MC; ++c) {
                M_src[u * MC + c] = A_raw[dual_map[c] * n_vars + u];
            }
        }
    }

    if (col_order.empty()) {
        col_order.resize(MC);
        for (int c = 0; c < MC; ++c) col_order[c] = c;
    }

    // Find pivot rows and pivot cols mod primes[0]
    uint64_t p0 = (uint64_t)primes[0];
    std::vector<uint32_t> M0(MR * MC);
    for (int i = 0; i < MR; ++i) {
        for (int j = 0; j < MC; ++j) {
            int64_t v = M_src[i * MC + col_order[j]] % (int64_t)p0;
            if (v < 0) v += p0;
            M0[i * MC + j] = (uint32_t)v;
        }
    }
    std::vector<int> row_perm(MR);
    for (int i = 0; i < MR; ++i) row_perm[i] = i;
    std::vector<int> piv_rows, piv_cols;
    std::vector<int> is_piv_pos(MC, 0);
    int r = 0;
    for (int c = 0; c < MC && r < MR; ++c) {
        int piv = -1;
        for (int i = r; i < MR; ++i) {
            if (M0[i * MC + c] != 0) { piv = i; break; }
        }
        if (piv < 0) continue;
        if (piv != r) {
            for (int j = c; j < MC; ++j) std::swap(M0[r * MC + j], M0[piv * MC + j]);
            std::swap(row_perm[r], row_perm[piv]);
        }
        uint64_t inv = mod_pow(M0[r * MC + c], p0 - 2, p0);
        M0[r * MC + c] = 1;
        for (int j = c + 1; j < MC; ++j) M0[r * MC + j] = (uint32_t)((uint64_t)M0[r * MC + j] * inv % p0);
        for (int i = r + 1; i < MR; ++i) {
            uint32_t f = M0[i * MC + c];
            if (!f) continue;
            uint64_t nf = p0 - f;
            uint32_t* ri = &M0[i * MC];
            const uint32_t* rr = &M0[r * MC];
            ri[c] = 0;
            for (int j = c + 1; j < MC; ++j) ri[j] = (uint32_t)((ri[j] + nf * rr[j]) % p0);
        }
        piv_rows.push_back(row_perm[r]);
        piv_cols.push_back(col_order[c]);
        is_piv_pos[c] = 1;
        r++;
    }
    int rk = r;
    std::vector<int> free_cols;
    for (int c = 0; c < MC; ++c) if (!is_piv_pos[c]) free_cols.push_back(col_order[c]);
    int n_free = (int)free_cols.size();
    int n_rhs = 1 + n_free;
    int width = rk + n_rhs;

    // Limit free columns if requested via argv[4]
    int max_free = (argc >= 5) ? atoi(argv[4]) : n_free;
    if (max_free < 0) max_free = n_free;
    if (max_free < n_free) {
        free_cols.resize(max_free);
        n_free = max_free;
        n_rhs = 1 + n_free;
        width = rk + n_rhs;
    }

    // Parallel over primes using std::thread
    int n_thr = std::min(n_primes, 12);
    std::vector<std::vector<int32_t>> out_blocks(n_primes);
    auto worker = [&](int tid) {
        std::vector<uint32_t> aug((size_t)rk * width);
        for (int pi = tid; pi < n_primes; pi += n_thr) {
            uint64_t p = (uint64_t)primes[pi];
            for (int i = 0; i < rk; ++i) {
                int orig_r = piv_rows[i];
                const int* arow = &M_src[orig_r * MC];
                uint32_t* mrow = &aug[(size_t)i * width];
                for (int j = 0; j < rk; ++j) {
                    int64_t vm = arow[piv_cols[j]] % (int64_t)p;
                    if (vm < 0) vm += p;
                    mrow[j] = (uint32_t)vm;
                }
                int64_t b0 = rhs_vec[orig_r] % (int64_t)p;
                if (b0 < 0) b0 += p;
                mrow[rk] = (uint32_t)b0;
                for (int k = 0; k < n_free; ++k) {
                    int64_t vm = (-arow[free_cols[k]]) % (int64_t)p;
                    if (vm < 0) vm += p;
                    mrow[rk + 1 + k] = (uint32_t)vm;
                }
            }
            for (int col = 0; col < rk; ++col) {
                int piv = -1;
                for (int i = col; i < rk; ++i) {
                    if (aug[(size_t)i * width + col] != 0) { piv = i; break; }
                }
                if (piv < 0) { fprintf(stderr, "Singular mod %llu\n", (unsigned long long)p); exit(2); }
                if (piv != col) {
                    uint32_t* r1 = &aug[(size_t)col * width];
                    uint32_t* r2 = &aug[(size_t)piv * width];
                    for (int j = col; j < width; ++j) std::swap(r1[j], r2[j]);
                }
                uint32_t* crow = &aug[(size_t)col * width];
                uint64_t inv = mod_pow(crow[col], p - 2, p);
                crow[col] = 1;
                for (int j = col + 1; j < width; ++j) crow[j] = (uint32_t)((uint64_t)crow[j] * inv % p);
                for (int i = 0; i < rk; ++i) {
                    if (i == col) continue;
                    uint32_t* irow = &aug[(size_t)i * width];
                    uint32_t f = irow[col];
                    if (!f) continue;
                    uint64_t nf = p - f;
                    irow[col] = 0;
                    for (int j = col + 1; j < width; ++j) {
                        irow[j] = (uint32_t)((irow[j] + nf * crow[j]) % p);
                    }
                }
            }
            out_blocks[pi].resize((size_t)rk * n_rhs);
            for (int i = 0; i < rk; ++i) {
                const uint32_t* irow = &aug[(size_t)i * width + rk];
                int32_t* orow = &out_blocks[pi][(size_t)i * n_rhs];
                for (int j = 0; j < n_rhs; ++j) orow[j] = (int32_t)irow[j];
            }
        }
    };
    std::vector<std::thread> ts;
    for (int t = 0; t < n_thr; ++t) ts.emplace_back(worker, t);
    for (auto& th : ts) th.join();

    FILE* fout = fopen(argv[3], "wb");
    fwrite(&rk, 4, 1, fout);
    fwrite(&n_free, 4, 1, fout);
    fwrite(&n_primes, 4, 1, fout);
    fwrite(piv_cols.data(), 4, rk, fout);
    fwrite(free_cols.data(), 4, n_free, fout);
    for (int pi = 0; pi < n_primes; ++pi) {
        fwrite(out_blocks[pi].data(), 4, (size_t)rk * n_rhs, fout);
    }
    fclose(fout);
    auto t1 = std::chrono::steady_clock::now();
    fprintf(stderr, "C++ mode=%d rk=%d/%d n_free=%d n_primes=%d done in %.3fs\n",
            mode, rk, MR, n_free, n_primes, std::chrono::duration<double>(t1 - t0).count());
    return 0;
}
