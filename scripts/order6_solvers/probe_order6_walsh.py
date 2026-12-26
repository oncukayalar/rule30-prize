#!/usr/bin/env python3
"""Fast exact C++ + Python synthesis probe for Order-6 Walsh coboundary & dual witnesses."""

from __future__ import annotations

import os
import json
import math
from pathlib import Path
import random
import struct
import subprocess
import sys
import time

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import colab_witness_search as sw  # noqa: E402

SCRATCH = Path(os.environ.get("ORDER6_SCRATCH", Path(__file__).resolve().parents[2] / "data/order_six_walsh"))
SCRATCH.mkdir(parents=True, exist_ok=True)

CPP_SRC = r"""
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
"""

def gen_primes(count: int) -> list[int]:
    out = []
    cand = (1 << 31) - 1
    while len(out) < count:
        if sw._is_prime(cand):
            out.append(cand)
        cand -= 2
    return out

PRIMES32 = gen_primes(32)

def compile_cpp() -> Path:
    cpp_path = SCRATCH / "order6_walsh_helper.cpp"
    bin_path = SCRATCH / "order6_walsh_helper"
    cpp_path.write_text(CPP_SRC)
    subprocess.check_call(["g++", "-O3", "-pthread", str(cpp_path), "-o", str(bin_path)])
    return bin_path

def write_input(path: Path, s0: int, m: int, d: int, primes: list[int], col_order: list[int] | None = None):
    w = m + 2
    size_w = 1 << w
    size_m = 1 << m
    masks = sw.low_weight_masks(w, d)
    pos_v = [[] for _ in range(size_m)]
    neg_v = [[] for _ in range(size_m)]
    for v in range(size_w):
        su = sw.step_window(v, m)
        cu = (v >> 1) & (size_m - 1)
        if su != cu:
            pos_v[su].append(v)
            neg_v[cu].append(v)
    row0 = masks.index(1 << (1 - s0))
    co = col_order if col_order is not None else []
    with open(path, "wb") as f:
        f.write(struct.pack("<iiii", len(masks), size_m - 1, row0, -size_w))
        f.write(struct.pack(f"<{len(masks)}i", *masks))
        for u in range(1, size_m):
            f.write(struct.pack("<ii", len(pos_v[u]), len(neg_v[u])))
            if pos_v[u]:
                f.write(struct.pack(f"<{len(pos_v[u])}i", *pos_v[u]))
            if neg_v[u]:
                f.write(struct.pack(f"<{len(neg_v[u])}i", *neg_v[u]))
        f.write(struct.pack("<i", len(primes)))
        f.write(struct.pack(f"<{len(primes)}i", *primes))
        f.write(struct.pack("<i", len(co)))
        if co:
            f.write(struct.pack(f"<{len(co)}i", *co))
    return masks, row0

def read_output(path: Path):
    with open(path, "rb") as f:
        rk, n_free, n_primes = struct.unpack("<iii", f.read(12))
        piv_cols = list(struct.unpack(f"<{rk}i", f.read(4 * rk)))
        free_cols = list(struct.unpack(f"<{n_free}i", f.read(4 * n_free)))
        n_rhs = 1 + n_free
        raw = [struct.unpack(f"<{rk * n_rhs}i", f.read(4 * rk * n_rhs)) for _ in range(n_primes)]
    return rk, n_free, n_primes, piv_cols, free_cols, raw

def ext_gcd(a: int, b: int):
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t

def hnf_reduce_fast(rows: list[list[int]], mod_d: int) -> list[list[int]]:
    """Exact upper-triangular row-HNF of span(rows) + mod_d * I_k, O(k) per col."""
    k = len(rows[0])
    h = [[0] * k for _ in range(k)]
    active = [list(r) for r in rows]
    for c in range(k):
        piv_row = [0] * k
        piv_row[c] = mod_d
        new_active = []
        for row in active:
            rc = row[c] % mod_d
            if rc == 0:
                if any(row[j] % mod_d != 0 for j in range(c + 1, k)):
                    new_active.append(row)
                continue
            g, u, v = ext_gcd(piv_row[c], rc)
            a_coef = -rc // g
            b_coef = piv_row[c] // g
            comb1 = [0] * k
            comb2 = [0] * k
            comb1[c] = g
            for j in range(c + 1, k):
                pj = piv_row[j]
                rj = row[j]
                comb1[j] = (u * pj + v * rj) % mod_d
                comb2[j] = (a_coef * pj + b_coef * rj) % mod_d
            piv_row = comb1
            if any(comb2[j] != 0 for j in range(c + 1, k)):
                new_active.append(comb2)
        h[c] = piv_row
        diag = piv_row[c]
        for r in range(c):
            q = h[r][c] // diag
            if q != 0:
                for j in range(c, k):
                    h[r][j] -= q * piv_row[j]
                    if j > c:
                        h[r][j] %= mod_d
        active = new_active
    return h

def intersect_congruence_hnf_fast(vk: list[list[int]], mod_d: int) -> list[list[int]]:
    """Exact row-HNF basis H (K x K) of {m in Z^K : forall j, mod_d | sum_k m_k * vk[k][j]}."""
    k = len(vk)
    n = len(vk[0])
    # Transpose for fast column access
    cur = [[1 if i == j else 0 for j in range(k)] for i in range(k)]
    active_rows = list(range(k))
    for j in range(n):
        col = [vk[t][j] % mod_d for t in range(k)]
        res = []
        nz_rows = []
        for i in range(k):
            ri = 0
            hi = cur[i]
            for t in range(k):
                if hi[t] and col[t]:
                    ri += hi[t] * col[t]
            ri %= mod_d
            res.append(ri)
            if ri != 0:
                nz_rows.append(i)
        if not nz_rows:
            continue
        piv = nz_rows[0]
        rpiv_val = res[piv]
        cpiv = cur[piv]
        for i in nz_rows[1:]:
            ri_val = res[i]
            g, u, v = ext_gcd(rpiv_val, ri_val)
            a_coef = -ri_val // g
            b_coef = rpiv_val // g
            ci = cur[i]
            new_p = [(u * cpiv[t] + v * ci[t]) % mod_d for t in range(k)]
            new_i = [(a_coef * cpiv[t] + b_coef * ci[t]) % mod_d for t in range(k)]
            cpiv = new_p
            cur[i] = new_i
            rpiv_val = g % mod_d
        g = math.gcd(rpiv_val, mod_d)
        mult = mod_d // g
        cur[piv] = [(mult * x) % mod_d for x in cpiv]
    H = hnf_reduce_fast(cur, mod_d)
    return H

def crt_reconstruct_all(raw, primes, rk, n_rhs, n_free):
    mod_all = math.prod(primes)
    lcm_all = 1
    x0_pq = []
    for i in range(rk):
        xv = sw.crt_combine([raw[pi][i * n_rhs] for pi in range(len(primes))], primes)
        rr = sw.rat_recon(xv, mod_all)
        if rr is None:
            return None
        x0_pq.append(rr)
        lcm_all = math.lcm(lcm_all, rr[1])
    vk_pq = [[(0, 1)] * rk for _ in range(n_free)]
    for i in range(rk):
        base = i * n_rhs
        for k in range(n_free):
            xv = sw.crt_combine([raw[pi][base + 1 + k] for pi in range(len(primes))], primes)
            rr = sw.rat_recon(xv, mod_all)
            if rr is None:
                return None
            vk_pq[k][i] = rr
            lcm_all = math.lcm(lcm_all, rr[1])
    return lcm_all, x0_pq, vk_pq

def probe_primal(bin_path: Path, d: int, m: int, n_primes: int = 28):
    t0 = time.time()
    primes = PRIMES32[:n_primes]
    fin = SCRATCH / f"primal_d{d}_m{m}.in"
    fout = SCRATCH / f"primal_d{d}_m{m}.out"
    write_input(fin, 0, m, d, primes)
    subprocess.check_call([str(bin_path), "0", str(fin), str(fout)])
    rk, n_free, np_used, piv_cols, free_cols, raw = read_output(fout)
    res = crt_reconstruct_all(raw, primes, rk, 1 + n_free, n_free)
    assert res is not None, f"CRT failed at d={d} m={m} with {n_primes} primes"
    D, x0_pq, vk_pq = res
    print(f"[primal d={d} m={m}] rk={rk} K={n_free} D_digits={len(str(D))} v2={(D & -D).bit_length()-1} crt={time.time()-t0:.2f}s", flush=True)
    # Build integer vectors of length 2^m - 1? Better: length rk + n_free! (piv_cols + free_cols)
    # x0_full[piv_cols[i]] = x0_int[i], vk_full[k][piv_cols[i]] = vk_int[k][i], vk_full[k][free_cols[k]] = D
    x0_int = [p * (D // q) for p, q in x0_pq]
    vk_int = [[vk_pq[k][i][0] * (D // vk_pq[k][i][1]) for i in range(rk)] for k in range(n_free)]
    # Notice: free_cols entries of vk are D (0 mod D) and x0 are 0 (0 mod D), so congruence mod D ONLY depends on piv_cols (rk entries)!
    t1 = time.time()
    H_aug = intersect_congruence_hnf_fast([x0_int] + vk_int, D)
    S_min = H_aug[0][0]
    print(f"[primal d={d} m={m}] H_aug ({n_free+1}x{n_free+1}) in {time.time()-t1:.2f}s! ==> S_min = {S_min} <==", flush=True)
    # Quick sanity check on H_aug[0]
    row0_h = H_aug[0]
    for i in range(rk):
        tot = row0_h[0] * x0_int[i] + sum(row0_h[1 + k] * vk_int[k][i] for k in range(n_free))
        assert tot % D == 0

def probe_dual(bin_path: Path, d: int, m: int, n_primes: int = 24, n_trials: int = 4):
    t0 = time.time()
    primes = PRIMES32[:n_primes]
    masks = sw.low_weight_masks(m + 2, d)
    row0 = masks.index(2)
    n_cols = len(masks) - 1
    rng = random.Random(100 + d)
    best_y = None
    for tr in range(n_trials):
        order = list(range(n_cols))
        if tr == 0:
            dual_map = [i for i in range(len(masks)) if i != row0]
            order.sort(key=lambda idx: (masks[dual_map[idx]].bit_count(), masks[dual_map[idx]]))
        else:
            rng.shuffle(order)
        fin = SCRATCH / f"dual_d{d}_m{m}.in"
        fout = SCRATCH / f"dual_d{d}_m{m}.out"
        write_input(fin, 0, m, d, primes, col_order=order)
        subprocess.check_call([str(bin_path), "1", str(fin), str(fout), "0"])
        rk, n_free, np_used, piv_cols, free_cols, raw = read_output(fout)
        res = crt_reconstruct_all(raw, primes, rk, 1 + n_free, 0)
        if res is None:
            print(f"[dual d={d} m={m} tr={tr}] CRT failed with {n_primes} primes")
            continue
        D, x0_pq, _ = res
        y = [0] * len(masks)
        y[row0] = D
        dual_map = [i for i in range(len(masks)) if i != row0]
        for i, col in enumerate(piv_cols):
            p, q = x0_pq[i]
            y[dual_map[col]] = p * (D // q)
        g = math.gcd(*[abs(v) for v in y if v != 0])
        y = [v // g for v in y]
        nnz = sum(1 for v in y if v != 0)
        max_abs = max(abs(v) for v in y)
        # Convert to physDual = fwht(y_full)!
        yf = [0] * (1 << (m + 2))
        for msk, val in zip(masks, y):
            yf[msk] = val
        pd = sw.fwht_exact(yf)
        gp = math.gcd(*[abs(v) for v in pd if v != 0])
        pd = [v // gp for v in pd]
        print(f"[dual d={d} m={m} tr={tr}] nnz_y={nnz} max|y|={max_abs} max|phys|={max(abs(v) for v in pd)} y[row0]={y[row0]}", flush=True)
        if best_y is None or max(abs(v) for v in pd) < best_y[0]:
            best_y = (max(abs(v) for v in pd), pd, y)
    print(f"[dual d={d} m={m}] done in {time.time()-t0:.2f}s, best max|phys|={best_y[0] if best_y else None}")

def main():
    bin_path = compile_cpp()
    for d, m in [(2, 2), (3, 4), (4, 6), (5, 8)]:
        probe_dual(bin_path, d, m, n_primes=12, n_trials=2)
    probe_primal(bin_path, 2, 3, n_primes=8)
    probe_primal(bin_path, 3, 5, n_primes=8)
    probe_primal(bin_path, 6, 11, n_primes=28)
    probe_dual(bin_path, 6, 10, n_primes=28, n_trials=2)

if __name__ == "__main__":
    main()
