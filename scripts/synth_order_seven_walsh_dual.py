#!/usr/bin/env python3
"""Synthesize and verify compact exact spectral dual witnesses for Rule30OrderSevenWalshDual.

Synthesizes:
  1. 17 interior-offset spectral duals for d = 2..5 (m = 2*d - 2) in small_interior_duals.json.
  2. Sharp order-7 spectral duals at m = 12 (w = 14) for s0 = 0 (idx0 = 1) and s0 = -1 (idx0 = 2)
     via C++ -O3 Dixon p-adic lifting, HNF congruence intersection, 1D-LLL, BigInt LLL, and Babai,
     saved to spec_dual_d7.json.
"""

from __future__ import annotations

import json
import math
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "scripts/order6_solvers"))
import colab_witness_search as sw  # noqa: E402
import probe_order6_walsh as po  # noqa: E402
import reduce_d6_fast as rd  # noqa: E402

WORKDIR = Path(os.environ.get("ORDER7_WORKDIR", str(Path(tempfile.gettempdir()) / "order7_walsh_work")))
OUT_DIR = Path(os.environ.get("ORDER7_OUT_DIR", str(ROOT / "data/order_seven_walsh")))
WORKDIR.mkdir(parents=True, exist_ok=True)
OUT_DIR.mkdir(parents=True, exist_ok=True)


DIXON_CPP = r"""
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <thread>
#include <algorithm>
#include <chrono>

static inline int popcnt(uint32_t x) { return __builtin_popcount(x); }
static inline int poppar(uint32_t x) { return __builtin_parity(x); }
static inline uint64_t mod_pow(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1; a %= m;
    while (e > 0) {
        if (e & 1) r = (uint64_t)((__uint128_t)r * a % m);
        a = (uint64_t)((__uint128_t)a * a % m);
        e >>= 1;
    }
    return r;
}

static inline uint32_t preimage4(uint32_t u, uint32_t top2, int m) {
    uint32_t v = (top2 & 3u) << m;
    for (int j = m - 1; j >= 0; --j) {
        uint32_t b = (v >> (j + 1)) & 1u;
        uint32_t c = (v >> (j + 2)) & 1u;
        uint32_t uj = (u >> j) & 1u;
        v |= ((uj ^ (b | c)) << j);
    }
    return v;
}

static inline int entry_half(uint32_t u, uint32_t msk, int m, const uint32_t* pr) {
    int s = 0;
    for (int t = 0; t < 4; ++t) s += poppar(pr[t] & msk) ? -1 : 1;
    if (((msk & 1u) == 0) && (((msk >> (m + 1)) & 1u) == 0))
        s -= poppar(u & (msk >> 1)) ? -4 : 4;
    return s / 2;
}

int main(int argc, char** argv) {
    // Args: d m L n_free out_bin [shuffle_seed]
    int d = atoi(argv[1]);
    int m = atoi(argv[2]);
    int L = atoi(argv[3]);
    int n_free = atoi(argv[4]);
    const char* out_path = argv[5];
    int shuffle_seed = (argc >= 7) ? atoi(argv[6]) : 0;

    const int w = m + 2, nw = 1 << w, nm = 1 << m, nv = nm - 1;
    const uint64_t P = 2147483647ULL;
    const int n_thr = 16;
    auto t0 = std::chrono::steady_clock::now();

    std::vector<uint32_t> masks_ge2;
    for (uint32_t msk = 1; msk < (uint32_t)nw; ++msk) {
        int wt = popcnt(msk);
        if (wt >= 2 && wt < d) masks_ge2.push_back(msk);
    }
    if (shuffle_seed > 0) {
        // Put high-weight masks not containing top bit (m+1) into free positions via deterministic hash shuffle
        uint64_t st = (uint64_t)shuffle_seed * 6364136223846793005ULL + 1442695040888963407ULL;
        for (int i = (int)masks_ge2.size() - 1; i > 0; --i) {
            st = st * 6364136223846793005ULL + 1442695040888963407ULL;
            int j = (int)((st >> 33) % (uint64_t)(i + 1));
            std::swap(masks_ge2[i], masks_ge2[j]);
        }
    } else if (shuffle_seed == 99) {
        // Put b13=1 and low-weight masks in pivots so free_cols are rich in b13=0, wt=d-1 coupled masks
        std::sort(masks_ge2.begin(), masks_ge2.end(), [m](uint32_t a, uint32_t b) {
            int ta = (a >> (m + 1)) & 1, tb = (b >> (m + 1)) & 1;
            int wa = popcnt(a), wb = popcnt(b);
            if (wa != wb) return wa < wb;
            if (ta != tb) return ta > tb;
            return a < b;
        });
    } else if (shuffle_seed < 0) {
        // Reverse: put weight 6 first in pivots, low-weight mixed, and sample from masks without top bit for free!
        std::sort(masks_ge2.begin(), masks_ge2.end(), [m](uint32_t a, uint32_t b) {
            int ta = (a >> (m + 1)) & 1, tb = (b >> (m + 1)) & 1;
            if (ta != tb) return ta > tb; // top-bit masks first (so free cols avoid top bit!)
            int wa = popcnt(a), wb = popcnt(b);
            return wa != wb ? wa > wb : a < b;
        });
    } else {
        std::sort(masks_ge2.begin(), masks_ge2.end(), [](uint32_t a, uint32_t b) {
            int wa = popcnt(a), wb = popcnt(b);
            return wa != wb ? wa < wb : a < b;
        });
    }
    int MC = (int)masks_ge2.size();

    std::vector<uint32_t> pre(nv * 4);
    for (int u = 1; u < nm; ++u)
        for (int t = 0; t < 4; ++t)
            pre[(u - 1) * 4 + t] = preimage4((uint32_t)u, (uint32_t)t, m);

    std::vector<uint32_t> M0((size_t)nv * MC);
    auto fill_m0 = [&](int tid) {
        for (int i = tid; i < nv; i += n_thr) {
            uint32_t u = (uint32_t)(i + 1);
            const uint32_t* pr = &pre[i * 4];
            uint32_t* row = &M0[(size_t)i * MC];
            for (int j = 0; j < MC; ++j) {
                int v = entry_half(u, masks_ge2[j], m, pr);
                row[j] = v < 0 ? (uint32_t)(P + v) : (uint32_t)v;
            }
        }
    };
    {
        std::vector<std::thread> ts;
        for (int t = 0; t < n_thr; ++t) ts.emplace_back(fill_m0, t);
        for (auto& th : ts) th.join();
    }

    std::vector<int> piv_cols, free_cols, is_piv(MC, 0);
    int r = 0;
    for (int c = 0; c < MC && r < nv; ++c) {
        int piv = -1;
        for (int i = r; i < nv; ++i) if (M0[(size_t)i * MC + c]) { piv = i; break; }
        if (piv < 0) continue;
        if (piv != r) for (int j = c; j < MC; ++j) std::swap(M0[(size_t)r * MC + j], M0[(size_t)piv * MC + j]);
        uint64_t inv = mod_pow(M0[(size_t)r * MC + c], P - 2, P);
        M0[(size_t)r * MC + c] = 1;
        for (int j = c + 1; j < MC; ++j) M0[(size_t)r * MC + j] = (uint32_t)((uint64_t)M0[(size_t)r * MC + j] * inv % P);
        if (nv - r - 1 > 64) {
            auto elim = [&](int tid) {
                const uint32_t* rr = &M0[(size_t)r * MC];
                for (int i = r + 1 + tid; i < nv; i += n_thr) {
                    uint32_t f = M0[(size_t)i * MC + c];
                    if (!f) continue;
                    uint64_t nf = P - f;
                    uint32_t* ri = &M0[(size_t)i * MC];
                    ri[c] = 0;
                    for (int j = c + 1; j < MC; ++j) ri[j] = (uint32_t)((ri[j] + nf * rr[j]) % P);
                }
            };
            std::vector<std::thread> ts;
            for (int t = 0; t < n_thr; ++t) ts.emplace_back(elim, t);
            for (auto& th : ts) th.join();
        } else {
            const uint32_t* rr = &M0[(size_t)r * MC];
            for (int i = r + 1; i < nv; ++i) {
                uint32_t f = M0[(size_t)i * MC + c];
                if (!f) continue;
                uint64_t nf = P - f;
                uint32_t* ri = &M0[(size_t)i * MC];
                ri[c] = 0;
                for (int j = c + 1; j < MC; ++j) ri[j] = (uint32_t)((ri[j] + nf * rr[j]) % P);
            }
        }
        piv_cols.push_back(c);
        is_piv[c] = 1;
        r++;
    }
    if (r != nv) { fprintf(stderr, "Rank deficient: %d/%d\n", r, nv); return 2; }
    M0.clear(); M0.shrink_to_fit();
    for (int c = 0; c < MC; ++c) if (!is_piv[c]) free_cols.push_back(c);
    if (n_free < 0 || n_free > (int)free_cols.size()) n_free = (int)free_cols.size();
    if (shuffle_seed == 99) {
        // Prioritize free columns with weight d-1 and top bit (m+1) clear, matching d=6 coupled modes
        std::vector<int> prio, rest;
        for (int c : free_cols) {
            uint32_t msk = masks_ge2[c];
            if (popcnt(msk) == d - 1 && ((msk & (1u << (m + 1))) == 0)) prio.push_back(c);
            else rest.push_back(c);
        }
        fprintf(stderr, "[dixon d=%d] prio(wt=%d,no_top)=%zu rest=%zu\n", d, d - 1, prio.size(), rest.size());
        std::reverse(prio.begin(), prio.end());
        free_cols = prio;
        for (int c : rest) free_cols.push_back(c);
    }
    free_cols.resize(n_free);

    auto t1 = std::chrono::steady_clock::now();
    fprintf(stderr, "[dixon d=%d m=%d] pivots=%d free=%d (%.2fs)\n",
            d, m, r, n_free, std::chrono::duration<double>(t1 - t0).count());

    std::vector<int8_t> Mpiv((size_t)nv * nv);
    std::vector<uint32_t> A((size_t)nv * nv);
    std::vector<uint32_t> C((size_t)nv * nv, 0);
    for (int i = 0; i < nv; ++i) {
        uint32_t u = (uint32_t)(i + 1);
        const uint32_t* pr = &pre[i * 4];
        for (int j = 0; j < nv; ++j) {
            int v = entry_half(u, masks_ge2[piv_cols[j]], m, pr);
            Mpiv[(size_t)i * nv + j] = (int8_t)v;
            A[(size_t)i * nv + j] = v < 0 ? (uint32_t)(P + v) : (uint32_t)v;
        }
        C[(size_t)i * nv + i] = 1;
    }
    for (int col = 0; col < nv; ++col) {
        int piv = -1;
        for (int i = col; i < nv; ++i) if (A[(size_t)i * nv + col]) { piv = i; break; }
        if (piv < 0) { fprintf(stderr, "singular!\n"); return 3; }
        if (piv != col) {
            for (int j = col; j < nv; ++j) std::swap(A[(size_t)col * nv + j], A[(size_t)piv * nv + j]);
            for (int j = 0; j < nv; ++j) std::swap(C[(size_t)col * nv + j], C[(size_t)piv * nv + j]);
        }
        uint64_t inv = mod_pow(A[(size_t)col * nv + col], P - 2, P);
        A[(size_t)col * nv + col] = 1;
        for (int j = col + 1; j < nv; ++j) A[(size_t)col * nv + j] = (uint32_t)((uint64_t)A[(size_t)col * nv + j] * inv % P);
        for (int j = 0; j < nv; ++j) C[(size_t)col * nv + j] = (uint32_t)((uint64_t)C[(size_t)col * nv + j] * inv % P);
        auto elim = [&](int tid) {
            const uint32_t* ar = &A[(size_t)col * nv];
            const uint32_t* cr = &C[(size_t)col * nv];
            for (int i = tid; i < nv; i += n_thr) {
                if (i == col) continue;
                uint32_t f = A[(size_t)i * nv + col];
                if (!f) continue;
                uint64_t nf = P - f;
                uint32_t* ai = &A[(size_t)i * nv];
                uint32_t* ci = &C[(size_t)i * nv];
                ai[col] = 0;
                for (int j = col + 1; j < nv; ++j) ai[j] = (uint32_t)((ai[j] + nf * ar[j]) % P);
                for (int j = 0; j < nv; ++j) ci[j] = (uint32_t)((ci[j] + nf * cr[j]) % P);
            }
        };
        std::vector<std::thread> ts;
        for (int t = 0; t < n_thr; ++t) ts.emplace_back(elim, t);
        for (auto& th : ts) th.join();
    }
    A.clear(); A.shrink_to_fit();
    auto t2 = std::chrono::steady_clock::now();
    fprintf(stderr, "[dixon d=%d] inverted Mpiv in %.2fs\n",
            d, std::chrono::duration<double>(t2 - t1).count());

    // RHS columns: 0 -> idx0=1 (s0=0), 1 -> idx0=2 (s0=-1), 2.. -> free_cols
    int n_rhs = 2 + n_free;
    std::vector<std::vector<int64_t>> R(n_rhs, std::vector<int64_t>(nv));
    for (int i = 0; i < nv; ++i) {
        uint32_t u = (uint32_t)(i + 1);
        const uint32_t* pr = &pre[i * 4];
        R[0][i] = -entry_half(u, 1u << 1, m, pr);
        R[1][i] = -entry_half(u, 1u << 2, m, pr);
        for (int k = 0; k < n_free; ++k) R[2 + k][i] = -entry_half(u, masks_ge2[free_cols[k]], m, pr);
    }

    // Also run parallel over k for all L steps so each thread keeps its own rm/ds and writes digits[k]
    std::vector<std::vector<uint32_t>> digits(n_rhs, std::vector<uint32_t>((size_t)L * nv));
    auto lift_worker = [&](int tid) {
        std::vector<uint32_t> rm(nv), ds(nv);
        for (int k = tid; k < n_rhs; k += n_thr) {
            for (int s = 0; s < L; ++s) {
                for (int j = 0; j < nv; ++j) {
                    int64_t v = R[k][j] % (int64_t)P;
                    if (v < 0) v += P;
                    rm[j] = (uint32_t)v;
                }
                for (int i = 0; i < nv; ++i) {
                    const uint32_t* cr = &C[(size_t)i * nv];
                    __uint128_t acc = 0;
                    for (int j = 0; j < nv; ++j) acc += (uint64_t)cr[j] * rm[j];
                    uint32_t dv = (uint32_t)(acc % P);
                    ds[i] = dv;
                    digits[k][(size_t)s * nv + i] = dv;
                }
                for (int i = 0; i < nv; ++i) {
                    const int8_t* mr = &Mpiv[(size_t)i * nv];
                    int64_t acc = R[k][i];
                    for (int j = 0; j < nv; ++j) acc -= (int64_t)mr[j] * (int64_t)ds[j];
                    if (acc % (int64_t)P != 0) { fprintf(stderr, "DIV FAIL s=%d k=%d i=%d\n", s, k, i); exit(4); }
                    R[k][i] = acc / (int64_t)P;
                }
            }
        }
    };
    {
        std::vector<std::thread> ts;
        for (int t = 0; t < std::min(n_thr, n_rhs); ++t) ts.emplace_back(lift_worker, t);
        for (auto& th : ts) th.join();
    }
    auto t3 = std::chrono::steady_clock::now();
    fprintf(stderr, "[dixon d=%d] lifted L=%d n_rhs=%d in %.2fs\n",
            d, L, n_rhs, std::chrono::duration<double>(t3 - t2).count());

    FILE* fout = fopen(out_path, "wb");
    fwrite(&nv, 4, 1, fout);
    fwrite(&L, 4, 1, fout);
    fwrite(&n_free, 4, 1, fout);
    std::vector<uint32_t> pm(nv), fm(n_free);
    for (int i = 0; i < nv; ++i) pm[i] = masks_ge2[piv_cols[i]];
    for (int k = 0; k < n_free; ++k) fm[k] = masks_ge2[free_cols[k]];
    fwrite(pm.data(), 4, nv, fout);
    fwrite(fm.data(), 4, n_free, fout);
    for (int k = 0; k < n_rhs; ++k) fwrite(digits[k].data(), 4, (size_t)L * nv, fout);
    fclose(fout);
    return 0;
}
"""


def compile_tools():
    dixon_cpp = WORKDIR / "dixon_dual.cpp"
    dixon_bin = WORKDIR / "dixon_dual"
    dixon_cpp.write_text(DIXON_CPP)
    subprocess.check_call(["g++", "-O3", "-pthread", str(dixon_cpp), "-o", str(dixon_bin)])

    lll_bin = WORKDIR / "lll_bigint"
    if not lll_bin.exists():
        subprocess.check_call(
            ["g++", "-O3", str(ROOT / "scripts/order6_solvers/lll_bigint.cpp"), "-o", str(lll_bin)]
        )

    h_bin = WORKDIR / "order6_walsh_helper"
    if not h_bin.exists():
        subprocess.check_call(
            [
                "g++",
                "-O3",
                "-pthread",
                str(ROOT / "scripts/order6_solvers/order6_walsh_helper.cpp"),
                "-o",
                str(h_bin),
            ]
        )
    return dixon_bin, lll_bin, h_bin


def verify_spec_dual(d: int, m: int, idx0: int, spec: list[int]) -> bool:
    w = m + 2
    nw = 1 << w
    nm = 1 << m
    assert len(spec) == nw
    for msk in range(nw):
        if msk.bit_count() >= d and spec[msk] != 0:
            return False
    if spec[1 << idx0] == 0:
        return False
    pd = sw.fwht_exact(spec)
    adj_pull = [0] * nm
    adj_pad = [0] * nm
    for v in range(nw):
        adj_pull[sw.step_window(v, m)] += pd[v]
        adj_pad[(v >> 1) & (nm - 1)] += pd[v]
    return adj_pull == adj_pad


def exact_babai(target: list[int], basis: list[list[int]], max_passes: int = 8) -> list[int]:
    m = len(basis)
    dim = len(target)
    max_b = max(max(abs(x) for x in r) for r in basis)
    max_t = max(abs(x) for x in target)
    shift = max(520, max_t.bit_length() + max_b.bit_length() + 128)

    def rdiv(num: int, den: int) -> int:
        if num >= 0:
            return (2 * num + den) // (2 * den)
        return -((-2 * num + den) // (2 * den))

    bstar = [[0] * dim for _ in range(m)]
    bnorm = [0] * m
    for i in range(m):
        bi = basis[i]
        vi = [x << shift for x in bi]
        for j in range(i):
            nj = bnorm[j]
            if nj > 0:
                bj = bstar[j]
                mij = (sum(bi[t] * bj[t] for t in range(dim)) << shift) // nj
                for t in range(dim):
                    vi[t] -= (mij * bj[t]) >> shift
        bstar[i] = vi
        bnorm[i] = sum(x * x for x in vi) >> shift
    cur = list(target)
    for _ in range(max_passes):
        changed = False
        for i in range(m - 1, -1, -1):
            ni = bnorm[i]
            if ni > 0:
                bi_star = bstar[i]
                num = sum(cur[t] * bi_star[t] for t in range(dim))
                c = rdiv(num, ni)
                if c != 0:
                    bi = basis[i]
                    for t in range(dim):
                        cur[t] -= c * bi[t]
                    changed = True
        if not changed:
            break
    return cur


def synth_d5_and_below(lll_bin: Path, h_bin: Path):
    configs = [
        (2, 2, [0, 2]),
        (3, 4, [0, 2, 3]),
        (4, 6, [0, 2, 3, 4, 5]),
        (5, 8, [0, 2, 3, 4, 5, 6, 7]),
    ]
    results = {}
    for d, m, idxs in configs:
        w = m + 2
        nw = 1 << w
        all_masks = sw.low_weight_masks(w, d)
        primes = po.PRIMES32[: (10 if d <= 4 else 16)]
        for idx0 in idxs:
            row0 = all_masks.index(1 << idx0)
            dual_map = [i for i in range(len(all_masks)) if i != row0]
            order = list(range(len(dual_map)))
            order.sort(key=lambda idx: (all_masks[dual_map[idx]].bit_count(), all_masks[dual_map[idx]]))
            fin = WORKDIR / f"sm_d{d}_i{idx0}.in"
            fout = WORKDIR / f"sm_d{d}_i{idx0}.out"
            size_w, size_m = 1 << w, 1 << m
            pos_v = [[] for _ in range(size_m)]
            neg_v = [[] for _ in range(size_m)]
            for v in range(size_w):
                su = sw.step_window(v, m)
                cu = (v >> 1) & (size_m - 1)
                if su != cu:
                    pos_v[su].append(v)
                    neg_v[cu].append(v)
            with open(fin, "wb") as f:
                f.write(struct.pack("<iiii", len(all_masks), size_m - 1, row0, -size_w))
                f.write(struct.pack(f"<{len(all_masks)}i", *all_masks))
                for u in range(1, size_m):
                    f.write(struct.pack("<ii", len(pos_v[u]), len(neg_v[u])))
                    if pos_v[u]:
                        f.write(struct.pack(f"<{len(pos_v[u])}i", *pos_v[u]))
                    if neg_v[u]:
                        f.write(struct.pack(f"<{len(neg_v[u])}i", *neg_v[u]))
                f.write(struct.pack("<i", len(primes)))
                f.write(struct.pack(f"<{len(primes)}i", *primes))
                f.write(struct.pack("<i", len(order)))
                f.write(struct.pack(f"<{len(order)}i", *order))
            max_free = 0 if d <= 4 else 129
            subprocess.check_call([str(h_bin), "1", str(fin), str(fout), str(max_free)], stderr=subprocess.DEVNULL)
            rk, n_free, _, piv_cols, free_cols, raw = po.read_output(fout)
            res = po.crt_reconstruct_all(raw, primes, rk, 1 + n_free, n_free)
            assert res is not None, f"CRT failed d={d} idx0={idx0}"
            D, x0_pq, vk_pq = res
            x0_int = [p * (D // q) for p, q in x0_pq]
            if n_free == 0:
                y = [0] * len(all_masks)
                y[row0] = D
                for i, col in enumerate(piv_cols):
                    y[dual_map[col]] = x0_int[i]
                g = math.gcd(*[abs(v) for v in y if v != 0])
                y = [v // g for v in y]
            else:
                vk_int = [[vk_pq[k][i][0] * (D // vk_pq[k][i][1]) for i in range(rk)] for k in range(n_free)]
                H_aug = po.intersect_congruence_hnf_fast([x0_int] + vk_int, D)
                n_m = len(all_masks)

                def y_from_hrow(hrow, inc_x0):
                    yv = [0] * n_m
                    s_val = hrow[0] if inc_x0 else 0
                    ms = hrow[1:] if inc_x0 else hrow
                    yv[row0] = s_val
                    for i, col in enumerate(piv_cols):
                        num = s_val * x0_int[i] + sum(ms[k] * vk_int[k][i] for k in range(n_free))
                        assert num % D == 0
                        yv[dual_map[col]] = num // D
                    for k, fc in enumerate(free_cols):
                        yv[dual_map[fc]] = ms[k]
                    return yv

                y_tgt = y_from_hrow(H_aug[0], True)
                y_basis = [y_from_hrow(H_aug[1 + i][1:], False) for i in range(n_free)]
                # Collapse large HNF entries with 1D-LLL before BigInt LLL
                big_col = max(range(n_m), key=lambda c: max(abs(r[c]) for r in y_basis))
                for r_it in range(4):
                    idxs_big = [i for i in range(n_free) if max(abs(x) for x in y_basis[i]) > 10**6]
                    if not idxs_big:
                        break
                    idxs_big.sort(key=lambda i: max(abs(x) for x in y_basis[i]), reverse=True)
                    n_blk = max(1, (len(idxs_big) + 39) // 40)
                    blks = (
                        [idxs_big[b * 40 : (b + 1) * 40] for b in range(n_blk)]
                        if r_it == 0
                        else [idxs_big[b::n_blk] for b in range(n_blk)]
                    )
                    for blk in blks:
                        if len(blk) >= 2:
                            rd.apply_block(y_basis, blk, n_m, col_ref=big_col)
                rd.reduce_target_by_basis(y_tgt, y_basis, col_ref=big_col)
                lin = WORKDIR / f"lll_sm_d{d}_i{idx0}.in"
                lout = WORKDIR / f"lll_sm_d{d}_i{idx0}.out"
                with open(lin, "w") as f:
                    f.write(f"{len(y_basis)} {n_m} 1\n")
                    for r in y_basis:
                        f.write(" ".join(str(x) for x in r) + "\n")
                    f.write(" ".join(str(x) for x in y_tgt) + "\n")
                subprocess.check_call([str(lll_bin), str(lin), str(lout), "99"], stderr=subprocess.DEVNULL)
                with open(lout) as f:
                    mm, _, _ = map(int, f.readline().split())
                    red_y = [list(map(int, f.readline().split())) for _ in range(mm)]
                    red_tgt = list(map(int, f.readline().split()))
                best = None
                for yv in [red_tgt] + [r for r in red_y if r[row0] != 0]:
                    g = math.gcd(*[abs(v) for v in yv if v != 0])
                    yc = [v // g for v in yv]
                    mx = max(abs(v) for v in yc)
                    if best is None or mx < best[0]:
                        best = (mx, yc)
                y = best[1]
            spec = [0] * nw
            for msk, val in zip(all_masks, y):
                spec[msk] = val
            assert verify_spec_dual(d, m, idx0, spec)
            nnz = sum(1 for v in spec if v != 0)
            mx = max(abs(v) for v in spec)
            results[f"d{d}_i{idx0}"] = {"d": d, "m": m, "idx0": idx0, "max_abs": mx, "nnz": nnz, "spec": spec}
            print(f"[small] d={d} m={m} idx0={idx0}: nnz={nnz:3d}/{nw:4d} max|spec|={mx} spec[1<<idx0]={spec[1<<idx0]}", flush=True)
    out_p = OUT_DIR / "small_interior_duals.json"
    out_p.write_text(json.dumps(results))
    print(f"[small] Saved {out_p}", flush=True)


def synth_d7(dixon_bin: Path, lll_bin: Path, L: int = 110, n_free: int = 120, shuffle_seed: int = 7):
    t0 = time.time()
    d, m, w = 7, 12, 14
    nw = 1 << w
    P = 2147483647
    mod_all = pow(P, L)
    bin_out = WORKDIR / f"dixon_d7_K{n_free}_s{shuffle_seed}_L{L}.bin"
    if not bin_out.exists():
        subprocess.check_call([str(dixon_bin), str(d), str(m), str(L), str(n_free), str(bin_out), str(shuffle_seed)])

    with open(bin_out, "rb") as f:
        nv, L_r, nf_r = struct.unpack("<iii", f.read(12))
        assert L_r == L and nf_r == n_free
        piv_masks = list(struct.unpack(f"<{nv}I", f.read(4 * nv)))
        free_masks = list(struct.unpack(f"<{n_free}I", f.read(4 * n_free)))
        n_rhs = 2 + n_free
        raw = [struct.unpack(f"<{L * nv}I", f.read(4 * L * nv)) for _ in range(n_rhs)]
    print(f"[d7] loaded Dixon output (nv={nv}, L={L}, n_free={n_free}) in {time.time()-t0:.2f}s", flush=True)

    def recon_col(k: int) -> tuple[int, list[tuple[int, int]]]:
        pqs = []
        lcm_k = 1
        arr = raw[k]
        for i in range(nv):
            xv = 0
            for s in range(L - 1, -1, -1):
                xv = xv * P + arr[s * nv + i]
            rr = sw.rat_recon(xv, mod_all)
            assert rr is not None, f"rat_recon failed k={k} i={i} at L={L}"
            pqs.append(rr)
            lcm_k = math.lcm(lcm_k, rr[1])
        return lcm_k, pqs

    lcm_all = 1
    all_pqs = []
    for k in range(n_rhs):
        lk, pqs = recon_col(k)
        lcm_all = math.lcm(lcm_all, lk)
        all_pqs.append(pqs)
        if k < 3 or (k + 1) % 20 == 0 or k + 1 == n_rhs:
            print(f"  [d7] reconstructed rhs {k+1}/{n_rhs}, D_digits={len(str(lcm_all))} ({time.time()-t0:.1f}s)", flush=True)

    D = lcm_all
    x_ints = [[p * (D // q) for p, q in pqs] for pqs in all_pqs]
    big_idx = [k for k in range(2, n_rhs) if len(str(math.lcm(*[q for _, q in all_pqs[k]]))) > 10]
    print(f"[d7] coupled free cols (D_digits > 10): {len(big_idx)} / {n_free}", flush=True)
    if len(big_idx) >= 2:
        sel_free_masks = [free_masks[k - 2] for k in big_idx]
        vk_int = [x_ints[k] for k in big_idx]
        D_big = math.lcm(
            math.lcm(*[q for _, q in all_pqs[0]]),
            math.lcm(*[q for _, q in all_pqs[1]]),
            *[math.lcm(*[q for _, q in all_pqs[k]]) for k in big_idx],
        )
        if D_big != D:
            D = D_big
            x_ints = [[p * (D // q) for p, q in pqs] for pqs in all_pqs]
            vk_int = [x_ints[k] for k in big_idx]
        n_free_use = len(big_idx)
    else:
        sel_free_masks = list(free_masks)
        vk_int = x_ints[2:]
        n_free_use = n_free

    out_obj = {}
    for rhs_idx, idx0, name in [(0, 1, "center_s0"), (1, 2, "west_sm1")]:
        t1 = time.time()
        x0_int = x_ints[rhs_idx]
        H_aug = po.intersect_congruence_hnf_fast([x0_int] + vk_int, D)
        print(f"[d7 {name}] H_aug ({n_free_use+1}x{n_free_use+1}) y0[idx0]={H_aug[0][0]} (digits={len(str(H_aug[0][0]))}) ({time.time()-t1:.2f}s)", flush=True)

        # Compact coordinate space: [idx0] + piv_masks + sel_free_masks (length dim = 1 + nv + n_free_use)
        dim = 1 + nv + n_free_use

        def y_from_hrow(hrow, inc_x0: bool) -> list[int]:
            yv = [0] * dim
            s_val = hrow[0] if inc_x0 else 0
            ms = hrow[1:] if inc_x0 else hrow
            yv[0] = s_val
            for i in range(nv):
                num = s_val * x0_int[i] + sum(ms[k] * vk_int[k][i] for k in range(n_free_use))
                assert num % D == 0
                yv[1 + i] = num // D
            for k in range(n_free_use):
                yv[1 + nv + k] = ms[k]
            return yv

        y_tgt = y_from_hrow(H_aug[0], True)
        y_basis = [y_from_hrow(H_aug[1 + i][1:], False) for i in range(n_free_use)]

        big_col = max(range(dim), key=lambda c: max(abs(r[c]) for r in y_basis))
        print(
            f"[d7 {name}] before 1D-LLL: max|y| digits={len(str(max(max(abs(x) for x in r) for r in y_basis)))}, ref_col={big_col}",
            flush=True,
        )
        for r_it in range(6):
            idxs_big = [i for i in range(n_free_use) if max(abs(x) for x in y_basis[i]) > 10**6]
            if not idxs_big:
                break
            idxs_big.sort(key=lambda i: max(abs(x) for x in y_basis[i]), reverse=True)
            n_blk = max(1, (len(idxs_big) + 39) // 40)
            blks = (
                [idxs_big[b * 40 : (b + 1) * 40] for b in range(n_blk)]
                if r_it % 2 == 0
                else [idxs_big[b::n_blk] for b in range(n_blk)]
            )
            for blk in blks:
                if len(blk) >= 2:
                    rd.apply_block(y_basis, blk, dim, col_ref=big_col)
            mx_b = max(max(abs(x) for x in r) for r in y_basis)
            print(f"[d7 {name}] 1D-LLL round {r_it}: max|y| digits={len(str(mx_b))} ({time.time()-t1:.1f}s)", flush=True)
            if mx_b < 10**8:
                break

        rd.reduce_target_by_basis(y_tgt, y_basis, col_ref=big_col)
        print(f"[d7 {name}] y_tgt after col-reduce: max|y| digits={len(str(max(abs(x) for x in y_tgt)))}", flush=True)

        lin = WORKDIR / f"lll_d7_{name}.in"
        lout = WORKDIR / f"lll_d7_{name}.out"
        with open(lin, "w") as f:
            f.write(f"{len(y_basis)} {dim} 1\n")
            for r in y_basis:
                f.write(" ".join(str(x) for x in r) + "\n")
            f.write(" ".join(str(x) for x in y_tgt) + "\n")
        print(f"[d7 {name}] running lll_bigint ({len(y_basis)} x {dim})...", flush=True)
        subprocess.check_call([str(lll_bin), str(lin), str(lout), "99"])

        with open(lout) as f:
            mm, _, _ = map(int, f.readline().split())
            red_y = [list(map(int, f.readline().split())) for _ in range(mm)]
            red_tgt = list(map(int, f.readline().split()))

        # Extra exact Babai pass
        red_tgt = exact_babai(red_tgt, red_y)
        best = None
        for label, yv in [("babai", red_tgt)] + [(f"b{i}", r) for i, r in enumerate(red_y) if r[0] != 0]:
            g = math.gcd(*[abs(v) for v in yv if v != 0])
            yc = [v // g for v in yv]
            mx = max(abs(v) for v in yc)
            if best is None or mx < best[0]:
                best = (mx, label, yc)
        mx, label, yc = best
        spec = [0] * nw
        spec[1 << idx0] = yc[0]
        for i, msk in enumerate(piv_masks):
            spec[msk] = yc[1 + i]
        for k, msk in enumerate(sel_free_masks):
            spec[msk] = yc[1 + nv + k]
        assert verify_spec_dual(d, m, idx0, spec), f"Verification failed for d=7 {name}!"
        nnz = sum(1 for v in spec if v != 0)
        out_obj[name] = {
            "d": d,
            "m": m,
            "idx0": idx0,
            "max_abs": mx,
            "bits": mx.bit_length(),
            "nnz": nnz,
            "src": label,
            "entries": [[msk, val] for msk, val in enumerate(spec) if val != 0],
        }
        print(
            f"[d7 {name}] VERIFIED BEST ({label}): max|spec|={mx} ({mx.bit_length()} bits), nnz={nnz}/{nw}, spec[1<<idx0]={spec[1<<idx0]} ({time.time()-t1:.1f}s)",
            flush=True,
        )

    out_p = OUT_DIR / "spec_dual_d7.json"
    out_p.write_text(json.dumps(out_obj))
    print(f"[d7] Saved {out_p} (total {time.time()-t0:.1f}s)", flush=True)


def to_lean_vec_z(vals: list[int], depth: int, indent: str = "  ") -> str:
    if depth >= 1 and depth <= 8 and all(v == 0 for v in vals):
        return f"sdZero{depth}"
    if depth == 0:
        assert len(vals) == 1
        return f"(.leaf ({vals[0]}))" if vals[0] < 0 else f"(.leaf {vals[0]})"
    evens = vals[0::2]
    odds = vals[1::2]
    if depth <= 3:
        return f"(.node {to_lean_vec_z(evens, depth - 1, '')} {to_lean_vec_z(odds, depth - 1, '')})"
    nxt = indent + "  "
    return (
        f"(.node\n{nxt}{to_lean_vec_z(evens, depth - 1, nxt)}\n"
        f"{nxt}{to_lean_vec_z(odds, depth - 1, nxt)})"
    )


def to_lean_chunked_z(name: str, vals: list[int], depth: int, chunk_depth: int = 8) -> tuple[str, str]:
    if depth <= chunk_depth:
        return "", to_lean_vec_z(vals, depth)
    k = depth - chunk_depth

    def split_vals(vs, rem):
        if rem == 0:
            return [vs]
        return split_vals(vs[0::2], rem - 1) + split_vals(vs[1::2], rem - 1)

    chunks = split_vals(vals, k)
    defs = []
    labels = []
    for i, ch in enumerate(chunks):
        if all(v == 0 for v in ch):
            labels.append(f"sdZero{chunk_depth}")
        else:
            cname = f"{name}_c{i}"
            defs.append(f"def {cname} : Vec {chunk_depth} :=\n{to_lean_vec_z(ch, chunk_depth)}")
            labels.append(cname)

    def combine(lbls, rem):
        if rem == 0:
            return lbls[0]
        half = len(lbls) // 2
        return f"(.node {combine(lbls[:half], rem - 1)} {combine(lbls[half:], rem - 1)})"

    return ("\n\n".join(defs) + "\n\n" if defs else ""), combine(labels, k)


def choose_d7_lane_bits(max_abs_list: list[int], m: int) -> tuple[int, list[int]]:
    w = m + 2
    biases = []
    max_lane = 0
    for mx in max_abs_list:
        b = 1
        while b <= mx:
            b <<= 1
        biases.append(b)
        max_lane = max(max_lane, 4 * (1 << m) * (2 * (b * (1 << w))))
    lb = 64
    while (1 << lb) < max_lane:
        lb *= 2
    return lb, biases


def verify_packed_adjoint_py(spec: list[int], m: int, bias: int, lb: int) -> None:
    w = m + 2
    assert len(spec) == (1 << w)
    assert all(-bias < z < bias for z in spec)
    assert 4 * (1 << m) * (2 * (bias * (1 << w))) <= (1 << lb)
    mask_lb = (1 << lb) - 1

    def build_pack(vs: list[int], depth: int) -> int:
        if depth == 0:
            return vs[0] + bias
        fl = build_pack(vs[0::2], depth - 1)
        fr = build_pack(vs[1::2], depth - 1)
        rep = 0
        for idx in range(1 << (depth - 1)):
            rep |= 1 << (lb * idx)
        bw2 = (2 * bias) << (depth - 1)
        sh = lb * (1 << (depth - 1))
        return (fl + fr) + (((fl + bw2 * rep) - fr) << sh)

    def adj_pad_right(depth: int, v: int) -> int:
        if depth == 0:
            return (v & mask_lb) + (v >> lb)
        sh = lb * (1 << depth)
        sh_out = lb * (1 << (depth - 1))
        return adj_pad_right(depth - 1, v & ((1 << sh) - 1)) + (adj_pad_right(depth - 1, v >> sh) << sh_out)

    def adj_pad(v: int) -> int:
        sh = lb * (1 << (m + 1))
        return adj_pad_right(m, (v & ((1 << sh) - 1)) + (v >> sh))

    def adj_pull_aux(depth: int, v: int, a: int, b: int) -> int:
        if depth == 0:
            return v
        sh = lb * (1 << (depth - 1))
        c0 = adj_pull_aux(depth - 1, v & ((1 << sh) - 1), b, 0)
        c1 = adj_pull_aux(depth - 1, v >> sh, b, 1)
        r0 = a ^ (b | 0)
        r1 = a ^ (b | 1)
        if (r0, r1) == (0, 0):
            la, ra = c0 + c1, 0
        elif (r0, r1) == (0, 1):
            la, ra = c0, c1
        elif (r0, r1) == (1, 0):
            la, ra = c1, c0
        else:
            la, ra = 0, c0 + c1
        return la + (ra << sh)

    def adj_pull(v: int) -> int:
        sh1 = lb * (1 << (m + 1))
        sh0 = lb * (1 << m)
        l_v = v & ((1 << sh1) - 1)
        r_v = v >> sh1
        u00 = l_v & ((1 << sh0) - 1)
        u01 = l_v >> sh0
        u10 = r_v & ((1 << sh0) - 1)
        u11 = r_v >> sh0
        return (adj_pull_aux(m, u00, 0, 0) + adj_pull_aux(m, u01, 0, 1)) + (
            adj_pull_aux(m, u10, 1, 0) + adj_pull_aux(m, u11, 1, 1)
        )

    pk = build_pack(spec, w)
    assert adj_pull(pk) == adj_pad(pk), "Packed adjoint equality failed in Python!"


def emit_lean_cert(out_lean: Path, include_west: bool = True):
    d7 = json.loads((OUT_DIR / "spec_dual_d7.json").read_text())
    sm = json.loads((OUT_DIR / "small_interior_duals.json").read_text())

    def expand_entries(obj: dict) -> list[int]:
        arr = [0] * (1 << (obj["m"] + 2))
        for msk, val in obj["entries"]:
            arr[msk] = val
        return arr

    c_obj = d7["center_s0"]
    w_obj = d7["west_sm1"]
    spec_c = expand_entries(c_obj)
    spec_w = expand_entries(w_obj)
    assert verify_spec_dual(7, 12, 1, spec_c)
    assert verify_spec_dual(7, 12, 2, spec_w)

    mx_list = [c_obj["max_abs"], w_obj["max_abs"]] if include_west else [c_obj["max_abs"]]
    lb, biases = choose_d7_lane_bits(mx_list, 12)
    b7_c = biases[0]
    b7_w = biases[1] if include_west else b7_c
    print(f"[emit] dLaneBits={lb}, B7={b7_c} (max|c|={c_obj['max_abs']}), B7West={b7_w} (max|w|={w_obj['max_abs']})", flush=True)
    verify_packed_adjoint_py(spec_c, 12, b7_c, lb)
    if include_west:
        verify_packed_adjoint_py(spec_w, 12, b7_w, lb)
    print("[emit] Packed Python cross-check PASSED!", flush=True)

    if lb == 64:
        mod0_expr = "4294967296 * 4294967296"
    elif lb == 128:
        mod0_expr = "let m64 := 4294967296 * 4294967296; m64 * m64"
    elif lb == 256:
        mod0_expr = "let m64 := 4294967296 * 4294967296; let m128 := m64 * m64; m128 * m128"
    else:
        raise ValueError(f"Unsupported lane bits: {lb}")

    rep_lines = ["def dRep0 : Nat := 1"]
    for k in range(1, 14):
        sh = lb * (1 << (k - 1))
        rep_lines.append(f"def dRep{k} : Nat := dRep{k - 1} + (dRep{k - 1} <<< {sh})")
    rep_at = ["def dRepAt : Nat → Nat"] + [f"  | {k} => dRep{k}" for k in range(13)] + ["  | _ => dRep13"]

    z_defs = ["def sdZero0 : Vec 0 := .leaf 0"]
    for k in range(1, 9):
        z_defs.append(f"def sdZero{k} : Vec {k} := .node sdZero{k - 1} sdZero{k - 1}")

    c_chunks, c_body = to_lean_chunked_z("specDual7", spec_c, 14, chunk_depth=8)
    w_section = ""
    if include_west:
        w_chunks, w_body = to_lean_chunked_z("specDual7West", spec_w, 14, chunk_depth=8)
        w_section = f"""
/-- Power-of-two lane bound for `specDual7West`. -/
def B7West : Nat := {b7_w}

{w_chunks}/-- Spectral dual witness ruling out west-shifted order-7 coboundaries of width `≤ 12`. -/
def specDual7West : Vec 14 :=
{w_body}

/-- Lower leaf bound check for `specDual7West`. -/
theorem specDual7West_min_gt : decide (-(B7West : Int) < Vec.minVal specDual7West) = true := by
  decide +kernel

/-- Upper leaf bound check for `specDual7West`. -/
theorem specDual7West_max_lt : decide (Vec.maxVal specDual7West < (B7West : Int)) = true := by
  decide +kernel

/-- All entries of `specDual7West` at Hamming weight `≥ 7` vanish. -/
theorem specDual7West_high_zero : allHighZero 7 specDual7West = true := by
  decide +kernel

/-- The unit-mask entry of `specDual7West` at index `2` is nonzero. -/
theorem specDual7West_unit_ne_zero : decide (unitMaskLeaf specDual7West 2 ≠ 0) = true := by
  decide +kernel

/-- Packed adjoint kernel check for `specDual7West`. -/
theorem specDual7West_adj_packed_ok :
    (adjPullPacked dLaneBits 12 (dFwhtPacked B7West specDual7West) ==
      adjPadPacked dLaneBits 12 (dFwhtPacked B7West specDual7West)) = true := by
  have hcheck : (let pk := dFwhtPacked B7West specDual7West
      adjPullPacked dLaneBits 12 pk == adjPadPacked dLaneBits 12 pk) = true := by
    decide +kernel
  exact hcheck
"""

    sm_sections = []
    for key in sorted(sm.keys()):
        obj = sm[key]
        d_i, m_i, idx0_i = obj["d"], obj["m"], obj["idx0"]
        spec_i = obj["spec"]
        assert verify_spec_dual(d_i, m_i, idx0_i, spec_i)
        name_i = f"specDual_{key}"
        sm_sections.append(
            f"""/-- Interior spectral dual witness for order `{d_i}`, width `{m_i}`, and spin index `{idx0_i}`. -/
def {name_i} : Vec {m_i + 2} :=
{to_lean_vec_z(spec_i, m_i + 2)}

/-- Verification check for `{name_i}`. -/
theorem {name_i}_ok : checkSmallSpecDual {d_i} {m_i} {idx0_i} {name_i} = true := by
  decide +kernel"""
        )

    sm_text = "\n\n".join(sm_sections)
    rep_block = "\n".join(rep_lines)
    rep_at_block = "\n".join(rep_at)
    z_block = "\n".join(z_defs)

    text = f"""module

public import Ruliology.CellularAutomata.Rule30Certificates.OrderSixWalsh

/-!
# Spectral dual certificates for order-7 sharp width and orders 2 through 5 interior offsets

Encodes exact spectral-space Farkas-Parseval dual witnesses proving that no nonzero-scale
one-step coboundary of potential width `m ≤ 12` cancels all Walsh coefficients below order `7`
(`specDual7` for site `0` at offset `s0 = 0`, and `specDual7West` for the west-shifted window
at `s0 = -1`), together with seventeen interior spectral duals covering all remaining non-edge
offsets for orders `2` through `5` at `m = 2 * d - 2`.

Order-7 witnesses are checked through unsigned bit-packed lane-parallel Walsh-Hadamard and
adjoint operators (`dFwhtPacked`, `adjPullPacked`, and `adjPadPacked`).
`Rule30OrderSevenWalshDual` proves soundness of these operators and connects the certificates to
arbitrary-offset and sharp-width impossibility theorems.
-/

@[expose] public section

set_option Elab.async false
set_option autoImplicit false

namespace Ruliology.CellularAutomata.Rule30OrderSevenWalshDual

open Rule30Jen Rule30OneStepWalshBarriers Rule30OrderSixWalsh

/-- Read the all-white (weight-0) leaf of a `Vec w` tree. -/
def zeroMaskLeaf : {{w : Nat}} → Vec w → Int
  | 0, .leaf v => v
  | _ + 1, .node l _ => zeroMaskLeaf l

/-- Read the single-bit mask leaf at position `idx` of a `Vec w` tree. -/
def unitMaskLeaf : {{w : Nat}} → Vec w → Nat → Int
  | 0, .leaf v, _ => v
  | _ + 1, .node _ r, 0 => zeroMaskLeaf r
  | _ + 1, .node l _, idx + 1 => unitMaskLeaf l idx

/-- Scaled spin at position `idx` represented on a `Vec w` tree. -/
def spinIdxVec (S : Int) : (w : Nat) → Nat → Vec w
  | 0, _ => .leaf S
  | w + 1, 0 => .node (constVec w S) (constVec w (-S))
  | w + 1, idx + 1 => padLeft (spinIdxVec S w idx)

/-- Check that `spec` is a valid spectral dual for order `d`, width `m`, and spin index `idx0`. -/
def checkSmallSpecDual (d m idx0 : Nat) (spec : Vec (m + 2)) : Bool :=
  allHighZero d spec && (unitMaskLeaf spec idx0 != 0) &&
    isZeroVec (Vec.sub (adjPullStep (Vec.fwht spec)) (adjPad (Vec.fwht spec)))

/-- Bit width per lane for packed order-7 FWHT and adjoint checks. -/
def dLaneBits : Nat := {lb}

/-- Lane modulus base `2 ^ dLaneBits`. -/
def dMod0 : Nat := {mod0_expr}

{rep_block}

{rep_at_block}

/-- Packed lane-parallel fast Walsh-Hadamard transform with leaf bias `B`. -/
def dFwhtPacked (B : Nat) : {{w : Nat}} → Vec w → Nat
  | 0, .leaf z => (z + (B : Int)).toNat
  | w + 1, .node l r =>
    let fl := dFwhtPacked B l
    let fr := dFwhtPacked B r
    let bw2 := (2 * B) <<< w
    let shift := dLaneBits * (1 <<< w)
    (fl + fr) + (((fl + bw2 * dRepAt w) - fr) <<< shift)

/-- Packed lane-parallel adjoint of `padRight`. -/
def adjPadRightPacked (lb : Nat) : (w : Nat) → Nat → Nat
  | 0, v => (v % (1 <<< lb)) + (v >>> lb)
  | w + 1, v =>
    let sh := lb * (1 <<< (w + 1))
    let shOut := lb * (1 <<< w)
    adjPadRightPacked lb w (v % (1 <<< sh)) + (adjPadRightPacked lb w (v >>> sh) <<< shOut)

/-- Packed lane-parallel adjoint of `fun psi => padLeft (padRight psi)`. -/
def adjPadPacked (lb m : Nat) (v : Nat) : Nat :=
  let sh := lb * (1 <<< (m + 1))
  adjPadRightPacked lb m ((v % (1 <<< sh)) + (v >>> sh))

/-- Packed lane-parallel adjoint of `pullStepAux`. -/
def adjPullStepAuxPacked (lb : Nat) : (m : Nat) → Nat → Bool → Bool → Nat
  | 0, v, _, _ => v
  | m + 1, v, a, b =>
    let sh := lb * (1 <<< m)
    let c0 := adjPullStepAuxPacked lb m (v % (1 <<< sh)) b false
    let c1 := adjPullStepAuxPacked lb m (v >>> sh) b true
    let leftAcc :=
      match rule a b false, rule a b true with
      | false, false => c0 + c1
      | false, true => c0
      | true, false => c1
      | true, true => 0
    let rightAcc :=
      match rule a b false, rule a b true with
      | true, true => c0 + c1
      | true, false => c0
      | false, true => c1
      | false, false => 0
    leftAcc + (rightAcc <<< sh)

/-- Packed lane-parallel adjoint of `pullStep`. -/
def adjPullPacked (lb m : Nat) (v : Nat) : Nat :=
  let sh1 := lb * (1 <<< (m + 1))
  let sh0 := lb * (1 <<< m)
  let lv := v % (1 <<< sh1)
  let rv := v >>> sh1
  let u00 := lv % (1 <<< sh0)
  let u01 := lv >>> sh0
  let u10 := rv % (1 <<< sh0)
  let u11 := rv >>> sh0
  (adjPullStepAuxPacked lb m u00 false false + adjPullStepAuxPacked lb m u01 false true) +
    (adjPullStepAuxPacked lb m u10 true false + adjPullStepAuxPacked lb m u11 true true)

{z_block}

/-- Power-of-two lane bound for `specDual7`. -/
def B7 : Nat := {b7_c}

{c_chunks}/-- Spectral dual witness ruling out order-7 one-step coboundaries of potential width `≤ 12`. -/
def specDual7 : Vec 14 :=
{c_body}

/-- Lower leaf bound check for `specDual7`. -/
theorem specDual7_min_gt : decide (-(B7 : Int) < Vec.minVal specDual7) = true := by
  decide +kernel

/-- Upper leaf bound check for `specDual7`. -/
theorem specDual7_max_lt : decide (Vec.maxVal specDual7 < (B7 : Int)) = true := by
  decide +kernel

/-- All entries of `specDual7` at Hamming weight `≥ 7` vanish. -/
theorem specDual7_high_zero : allHighZero 7 specDual7 = true := by
  decide +kernel

/-- The unit-mask entry of `specDual7` at index `1` is nonzero. -/
theorem specDual7_unit_ne_zero : decide (unitMaskLeaf specDual7 1 ≠ 0) = true := by
  decide +kernel

/-- Packed adjoint kernel check for `specDual7`. -/
theorem specDual7_adj_packed_ok :
    (adjPullPacked dLaneBits 12 (dFwhtPacked B7 specDual7) ==
      adjPadPacked dLaneBits 12 (dFwhtPacked B7 specDual7)) = true := by
  have hcheck : (let pk := dFwhtPacked B7 specDual7
      adjPullPacked dLaneBits 12 pk == adjPadPacked dLaneBits 12 pk) = true := by
    decide +kernel
  exact hcheck
{w_section}
{sm_text}

end Ruliology.CellularAutomata.Rule30OrderSevenWalshDual
"""
    out_lean.parent.mkdir(parents=True, exist_ok=True)
    out_lean.write_text(text)
    print(f"[emit] Wrote {out_lean} ({len(text)} bytes, {text.count(chr(10))} lines)", flush=True)


def main():
    mode = sys.argv[1] if len(sys.argv) > 1 else "all"
    if mode in ("all", "small", "d7"):
        dixon_bin, lll_bin, h_bin = compile_tools()
        if mode in ("all", "small"):
            synth_d5_and_below(lll_bin, h_bin)
        if mode in ("all", "d7"):
            L = int(os.environ.get("ORDER7_DIXON_L", "135"))
            n_free = int(os.environ.get("ORDER7_N_FREE", "180"))
            seed = int(os.environ.get("ORDER7_SEED", "99"))
            synth_d7(dixon_bin, lll_bin, L=L, n_free=n_free, shuffle_seed=seed)
    if mode in ("all", "emit"):
        out_lean = Path(
            os.environ.get(
                "ORDER7_OUT_LEAN",
                str(ROOT / "lean_contributions/Ruliology/CellularAutomata/Rule30Certificates/OrderSevenWalshDual.lean"),
            )
        )
        inc_west = os.environ.get("ORDER7_INCLUDE_WEST", "1") != "0"
        emit_lean_cert(out_lean, include_west=inc_west)


if __name__ == "__main__":
    main()
