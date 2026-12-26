#!/usr/bin/env python3
"""Option 2: Automated certificate search for all-length Rule 30 > Rule 210 separation.

Matches Rule30MaskedClasses.lean 1-for-1:
  A=0, B=1, C=2; kappa=1 (Rule 30).
  phi(A,0)=A, phi(A,1)=C; phi(B,0)=C, phi(B,1)=A; phi(C,0)=C, phi(C,1)=B.
  On reversed class words r: G(c, []) = [], G(c, x::r) = phi(x, c) :: G(isC x, r).
  A word r is in R_{m+1}^rev iff r = y :: G(beta, r') with r' in R_m^rev and
    (y=A, beta=0), (y=B, beta=1), (y=C, beta=0), or (y=C, beta=1).

Probes:
  1. Exact baseline enumeration of R_m and D_m for m = 0..14.
  2. Probe 2A: Self-certified prefix-closed regular sublanguage pruning
     L(A) subset {[]} union Img(L(A)) for de Bruijn SFT orders k = 1..7,
     using exact on-the-fly preimage NFA determinization and Perron-Frobenius
     spectral radius rho(A).
  3. Probe 2B: Cross-swap suffix catalog (length 2..7) and collision-recovery
     coverage of new(m+1) for m = 4..13.
"""

from __future__ import annotations

from collections import deque
import json
from pathlib import Path
import time

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "data/local_explorations"
OUT_DIR.mkdir(parents=True, exist_ok=True)

A, B, C = 0, 1, 2
NAMES = ("A", "B", "C")

# PHI[x][c]
PHI = (
    (A, C),  # A
    (C, A),  # B
    (C, B),  # C
)
# INV_PHI[c][y] = list of (x, next_c) such that PHI[x][c] == y
INV_PHI = (
    (
        ((A, 0),),          # c=0, y=A
        (),                 # c=0, y=B (dead!)
        ((B, 0), (C, 1)),   # c=0, y=C
    ),
    (
        ((B, 0),),          # c=1, y=A
        ((C, 1),),          # c=1, y=B
        ((A, 0),),          # c=1, y=C
    ),
)
# Initial letter choices: (y) -> list of beta values
INIT_BETAS = (
    (0,),     # y=A
    (1,),     # y=B
    (0, 1),   # y=C
)


def fmt_word(w: tuple[int, ...]) -> str:
    return "".join(NAMES[x] for x in w)


def G_rev(c: int, r: tuple[int, ...]) -> tuple[int, ...]:
    out = []
    cur = c
    for x in r:
        out.append(PHI[x][cur])
        cur = 1 if x == C else 0
    return tuple(out)


def F_fwd(beta: int, xi: tuple[int, ...]) -> tuple[int, ...]:
    return G_rev(beta, xi[::-1])[::-1]


def enumerate_R_and_D(max_m: int = 14):
    """Enumerate exact reversed class words R_m^rev (as packed base-3 ints) and D_m."""
    t0 = time.time()
    # Represent reversed word r of length m as base-3 integer with r[0] in lowest trit
    # Wait: for fast trie/hash, represent forward word w as base-3 int with last char in lowest trit
    # Actually keeping reversed word as r[0] = LSB makes G_rev easy via table? Just use bytes!
    # For m=14, 272,250 words of length 14 in Python ints/tuples takes ~0.5 s with packed int!
    # Pack forward word: w = (w_0 .. w_{m-1}) with w_{m-1} as lowest trit (or use int tuple of length m)
    # Use precomputed transition on int: G_rev works from head -> put r[0] in LSB (shift right).
    pow3 = [3**i for i in range(max_m + 2)]
    R_prev = {0}  # length 0
    R_counts = [1]
    D_counts = [1]
    # Note: a double eta (length m) has eta ++ [A] in R_{m+1} and eta ++ [B] in R_{m+1}.
    # In forward representation (w_0 .. w_{m-1} with w_{m-1} = LSB):
    #   eta*3 + A in R_{m+1} AND eta*3 + B in R_{m+1}.
    # For G(c, r): since F(beta, xi) = G(beta, xi[::-1])[::-1],
    #   putting xi[-1] = LSB means iterating LSB->MSB computes F(beta, xi) directly!
    def apply_F(beta: int, x: int, length: int) -> int:
        cur = beta
        res = 0
        rem = x
        for i in range(length):
            rem, ch = divmod(rem, 3)
            res += PHI[ch][cur] * pow3[i]
            cur = 1 if ch == C else 0
        return res

    # Save D_m sets for Probe 2B (forward packed ints) and sample k-grams for Probe 2A
    R_all_counts_ok = True
    expected_K = [1, 3, 8, 20, 50, 124, 302, 729, 1741, 4119, 9654, 22461, 51886, 119149, 272250]
    expected_D = [1, 2, 4, 10, 24, 54, 125, 283, 637, 1416, 3153, 6964, 15377, 33952, 74809]
    D_sets: list[set[int]] = [{0}]
    R_final = None
    R_sets_small: dict[int, set[int]] = {0: R_prev}
    for m in range(max_m):
        R_next = set()
        # Generate R_{m+1} from R_m:
        # w' = F_beta(xi) * 3 + ofLetter(gamma, beta)
        #   beta=0 -> last char in {A=0, C=2}
        #   beta=1 -> last char in {B=1, C=2}
        # So to check D_m: F_0(xi)*3 + A and F_1(xi)*3 + B -> eta in F_0(R_m) & F_1(R_m)!
        F0 = set()
        F1 = set()
        for xi in R_prev:
            y0 = apply_F(0, xi, m)
            y1 = apply_F(1, xi, m)
            F0.add(y0)
            F1.add(y1)
        D_next_pre = F0 & F1  # wait: this is D_m (doubles of length m)!
        if m > 0:
            D_sets.append(D_next_pre)
            D_counts.append(len(D_next_pre))
        for y in F0:
            R_next.add(y * 3 + A)
            R_next.add(y * 3 + C)
        for y in F1:
            R_next.add(y * 3 + B)
            R_next.add(y * 3 + C)
        R_counts.append(len(R_next))
        R_prev = R_next
        if m + 1 <= 10:
            R_sets_small[m + 1] = R_next
        if m + 1 == max_m:
            R_final = R_next
    # Also compute D_{max_m}
    F0_end = {apply_F(0, xi, max_m) for xi in R_prev}
    F1_end = {apply_F(1, xi, max_m) for xi in R_prev}
    D_end = F0_end & F1_end
    D_sets.append(D_end)
    D_counts.append(len(D_end))

    for i in range(min(len(R_counts), len(expected_K))):
        assert R_counts[i] == expected_K[i], f"K({i}) mismatch: {R_counts[i]} vs {expected_K[i]}"
        assert D_counts[i] == expected_D[i], f"D({i}) mismatch: {D_counts[i]} vs {expected_D[i]}"

    return {
        "K": R_counts,
        "D": D_counts,
        "R_sets_small": R_sets_small,
        "R_final": R_final,
        "D_sets": D_sets,
        "elapsed_sec": round(time.time() - t0, 3),
    }


def extract_rev_kgrams(R_final: set[int], length_R: int, k: int) -> set[tuple[int, ...]]:
    """From forward packed words in R_final (length length_R), extract all length-k reversed factors."""
    # Forward word w has w_0 in highest trit, w_{L-1} in lowest trit.
    # Reversed word r = w[::-1] has r_0 = w_{L-1} (LSB). So every k-gram in r is just
    # a window of k consecutive base-3 digits (reading LSB -> MSB)!
    mod_k = 3**k
    seen_ints = set()
    for w in R_final:
        rem = w
        for _ in range(length_R - k + 1):
            seen_ints.add(rem % mod_k)
            rem //= 3
    out = set()
    for val in seen_ints:
        rem = val
        tup = []
        for _ in range(k):
            rem, d = divmod(rem, 3)
            tup.append(d)
        out.add(tuple(tup))
    return out


def trim_dfa(trans: dict[int, list[int]], start: int = 0) -> tuple[dict[int, list[int]], int, dict[int, int]]:
    """Keep only states reachable from start that can also stay alive forever (SCC/infinite-path trim)."""
    # First keep reachable from start
    reach = {start}
    q = deque([start])
    while q:
        u = q.popleft()
        for v in trans.get(u, (-1, -1, -1)):
            if v >= 0 and v not in reach:
                reach.add(v)
                q.append(v)
    # Iteratively drop states with out-degree 0
    alive = set(reach)
    while True:
        drop = set()
        for u in alive:
            row = trans.get(u, (-1, -1, -1))
            if all(v not in alive for v in row):
                drop.add(u)
        if not drop:
            break
        alive -= drop
    if start not in alive:
        return {}, -1, {}
    order = [start] + sorted(u for u in alive if u != start)
    remap = {u: i for i, u in enumerate(order)}
    new_trans = {}
    for u in order:
        row = trans[u]
        new_trans[remap[u]] = [remap[v] if v in alive else -1 for v in row]
    return new_trans, 0, remap


def spectral_radius(trans: dict[int, list[int]]) -> float:
    n = len(trans)
    if n == 0:
        return 0.0
    mat = np.zeros((n, n), dtype=np.float64)
    for u, row in trans.items():
        for v in row:
            if v >= 0:
                mat[u, v] += 1.0
    # Power iteration (works well even for large sparse matrices)
    v = np.ones(n, dtype=np.float64) / np.sqrt(n)
    lam = 0.0
    for _ in range(300):
        nv = mat @ v
        nrm = float(np.linalg.norm(nv))
        if nrm == 0.0:
            return 0.0
        nv /= nrm
        lam_new = float(nv @ (mat @ nv))
        if abs(lam_new - lam) < 1e-11:
            lam = lam_new
            break
        lam = lam_new
        v = nv
    return lam


def build_debruijn_sft(k: int, R_final: set[int], length_R: int) -> tuple[dict[int, list[int]], list[tuple[int, ...]]]:
    """Build prefix-closed de Bruijn DFA on reversed words with allowed (k+1)-grams from R_final.

    States are reversed prefixes of length <= k (start = ()).
    Transition on letter y from state s goes to (s + (y,))[-k:] provided the full
    transition word s + (y,) is allowed (every factor of length <= k+1 occurs in R_final^rev).
    Wait: for exact reversed-word start condition, start state is () so initial length <= k
    prefixes must also be prefixes of R_final^rev!
    """
    allowed = extract_rev_kgrams(R_final, length_R, k + 1)
    # Also extract actual prefixes of length <= k+1 of R_final^rev
    allowed_prefixes = {()}
    for L in range(1, k + 2):
        mod_L = 3**L
        for w in R_final:
            val = w % mod_L
            rem = val
            tup = []
            for _ in range(L):
                rem, d = divmod(rem, 3)
                tup.append(d)
            allowed_prefixes.add(tuple(tup))

    states = [()]
    idx = {(): 0}
    trans: dict[int, list[int]] = {}
    q = deque([()])
    while q:
        s = q.popleft()
        si = idx[s]
        row = [-1, -1, -1]
        for y in range(3):
            ext = s + (y,)
            if len(ext) <= k:
                if ext not in allowed_prefixes:
                    continue
                ns = ext
            else:
                if ext not in allowed:
                    continue
                ns = ext[1:]
            ni = idx.get(ns)
            if ni is None:
                ni = len(states)
                idx[ns] = ni
                states.append(ns)
                q.append(ns)
            row[y] = ni
        trans[si] = row
    return trans, states


def check_self_inclusion(trans: dict[int, list[int]], start: int = 0, subset_cap: int = 40000):
    """Check L(A) subset {[]} union Img(L(A)) by exact on-the-fly subset BFS.

    Uses integer bitmask for S subset Q_A x {0, 1} (bit 2*q + c).
    Returns (certified: bool, status: str, counterexample: tuple[int,...] | None, visited_pairs: int).
    """
    n = len(trans)
    if n == 0:
        return True, "empty_dfa", None, 0

    def step_nfa(S_mask: int, y: int) -> int:
        nxt = 0
        m = S_mask
        while m:
            lsb = m & -m
            idx_qc = lsb.bit_length() - 1
            m ^= lsb
            q, c = idx_qc >> 1, idx_qc & 1
            row_q = trans[q]
            for x, nc in INV_PHI[c][y]:
                nq = row_q[x]
                if nq >= 0:
                    nxt |= 1 << ((nq << 1) | nc)
        return nxt

    # Initial transitions from start on length-1 letter y:
    # We track (q_A, S_mask) after reading >= 1 letter.
    seen = set()
    q_bfs = deque()
    parent: dict[tuple[int, int], tuple[tuple[int, int] | None, int]] = {}
    row0 = trans[start]
    for y in range(3):
        nq = row0[y]
        if nq < 0:
            continue
        S0 = 0
        for beta in INIT_BETAS[y]:
            S0 |= 1 << ((start << 1) | beta)
        # Note: S0 is always nonempty because start exists and INIT_BETAS[y] is nonempty
        st = (nq, S0)
        if st not in seen:
            seen.add(st)
            q_bfs.append(st)
            parent[st] = (None, y)

    while q_bfs:
        qa, sm = q_bfs.popleft()
        row_qa = trans[qa]
        for y in range(3):
            nqa = row_qa[y]
            if nqa < 0:
                continue
            nsm = step_nfa(sm, y)
            if nsm == 0:
                # Reconstruct shortest counterexample word!
                word = [y]
                cur = (qa, sm)
                while cur is not None:
                    prev, ch = parent[cur]
                    word.append(ch)
                    cur = prev
                word.reverse()
                return False, "counterexample", tuple(word), len(seen)
            nst = (nqa, nsm)
            if nst not in seen:
                if len(seen) >= subset_cap:
                    return False, "subset_cap", None, len(seen)
                seen.add(nst)
                q_bfs.append(nst)
                parent[nst] = ((qa, sm), y)
    return True, "certified", None, len(seen)


def forbid_exact_word_in_dfa(trans: dict[int, list[int]], start: int, word: tuple[int, ...]) -> tuple[dict[int, list[int]], int]:
    """Delete the last transition on a minimal bad path? Better: intersect A with DFA avoiding factor `word`."""
    # Wait: forbidding `word` as a PREFIX (starting from q0) is safe and removes ONLY words
    # starting with `word` (never over-pruning valid words elsewhere!).
    # Wait: we don't even have to restrict to prefix — removing the exact last edge of `word`
    # when A is a de Bruijn graph only works if state distinguishes `word`.
    # Intersecting A with the prefix-avoider of `word` only adds len(word) states!
    L = len(word)
    # Build product states (qa, matched_len) where matched_len < L
    states = [(start, 0)]
    idx = {(start, 0): 0}
    new_trans: dict[int, list[int]] = {}
    q = deque([(start, 0)])
    while q:
        qa, ml = q.popleft()
        si = idx[(qa, ml)]
        row_a = trans[qa]
        row_new = [-1, -1, -1]
        for y in range(3):
            nqa = row_a[y]
            if nqa < 0:
                continue
            if ml < L and y == word[ml]:
                nml = ml + 1
                if nml == L:
                    # Forbidden prefix!
                    continue
            else:
                nml = L + 1  # already diverged from the forbidden prefix!
            nst = (nqa, nml)
            ni = idx.get(nst)
            if ni is None:
                ni = len(states)
                idx[nst] = ni
                states.append(nst)
                q.append(nst)
            row_new[y] = ni
        new_trans[si] = row_new
    trimmed, nstart, _ = trim_dfa(new_trans, 0)
    return trimmed, nstart


def probe_2a_self_certified(R_final: set[int], length_R: int) -> list[dict]:
    """Test self-certified SFT pruning for k = 1..5."""
    results = []
    for k in range(1, 6):
        t0 = time.time()
        trans, states = build_debruijn_sft(k, R_final, length_R)
        trans, start, _ = trim_dfa(trans, 0)
        init_states = len(trans)
        init_rho = spectral_radius(trans)
        pruned_words = []
        status = ""
        certified = False
        visited = 0
        cur_trans, cur_start = trans, start
        for it in range(120):
            if len(cur_trans) > 4000:
                status = "dfa_size_cap"
                break
            ok, st, cex, vis = check_self_inclusion(cur_trans, cur_start, subset_cap=25000)
            visited = max(visited, vis)
            status = st
            if ok:
                certified = True
                break
            if st != "counterexample" or cex is None:
                break
            pruned_words.append(fmt_word(cex))
            cur_trans, cur_start = forbid_exact_word_in_dfa(cur_trans, cur_start, cex)
            if len(cur_trans) == 0:
                status = "pruned_to_empty"
                break
        final_rho = spectral_radius(cur_trans)
        rec = {
            "k": k,
            "init_states": init_states,
            "init_rho": round(init_rho, 6),
            "certified": certified,
            "status": status,
            "final_states": len(cur_trans),
            "final_rho": round(final_rho, 6),
            "pruned_count": len(pruned_words),
            "sample_pruned_words": pruned_words[:12],
            "max_subset_pairs": visited,
            "elapsed_sec": round(time.time() - t0, 3),
        }
        # Save certificate if we hit rho > 2.0!
        if certified and final_rho > 2.0:
            cert_path = OUT_DIR / f"self_certified_k{k}_rho_gt_2.json"
            cert_path.write_text(
                json.dumps({"k": k, "rho": final_rho, "states": len(cur_trans), "trans": cur_trans}, indent=2)
            )
            rec["saved_cert"] = str(cert_path)
        results.append(rec)
        print(
            f"[2A] k={k}: init={init_states} (rho={init_rho:.5f}) -> "
            f"status={status} certified={certified} final={len(cur_trans)} (rho={final_rho:.5f}) "
            f"pruned={len(pruned_words)} max_pairs={visited} sec={rec['elapsed_sec']}",
            flush=True,
        )
    return results


def probe_2a_edge_prune_sft(R_final: set[int], length_R: int) -> list[dict]:
    """Also test pure SFT edge pruning: forbid every (k+1)-gram suffix of a counterexample word."""
    results = []
    for k in range(1, 7):
        t0 = time.time()
        trans, states = build_debruijn_sft(k, R_final, length_R)
        trans, start, _ = trim_dfa(trans, 0)
        init_states = len(trans)
        init_rho = spectral_radius(trans)
        cur_trans, cur_start = dict(trans), start
        removed_suffixes = []
        certified = False
        status = ""
        visited = 0

        # Track forbidden (k+1)-grams by rebuilding from allowed
        allowed = extract_rev_kgrams(R_final, length_R, k + 1)
        allowed_prefixes = {()}
        for L in range(1, k + 2):
            mod_L = 3**L
            for w in R_final:
                rem = w % mod_L
                tup = []
                for _ in range(L):
                    rem, d = divmod(rem, 3)
                    tup.append(d)
                allowed_prefixes.add(tuple(tup))

        def rebuild():
            st_list = [()]
            idx_m = {(): 0}
            tr: dict[int, list[int]] = {}
            q = deque([()])
            while q:
                s = q.popleft()
                si = idx_m[s]
                row = [-1, -1, -1]
                for y in range(3):
                    ext = s + (y,)
                    if len(ext) <= k:
                        if ext not in allowed_prefixes:
                            continue
                        ns = ext
                    else:
                        if ext not in allowed:
                            continue
                        ns = ext[1:]
                    ni = idx_m.get(ns)
                    if ni is None:
                        ni = len(st_list)
                        idx_m[ns] = ni
                        st_list.append(ns)
                        q.append(ns)
                    row[y] = ni
                tr[si] = row
            return trim_dfa(tr, 0)

        for it in range(1000):
            cur_trans, cur_start, _ = rebuild()
            if len(cur_trans) == 0:
                status = "pruned_to_empty"
                break
            ok, st, cex, vis = check_self_inclusion(cur_trans, cur_start, subset_cap=30000)
            visited = max(visited, vis)
            status = st
            if ok:
                certified = True
                break
            if st != "counterexample" or cex is None:
                break
            if len(cex) <= k:
                allowed_prefixes.discard(cex)
                removed_suffixes.append("P:" + fmt_word(cex))
            else:
                suf = cex[-(k + 1) :]
                if suf in allowed:
                    allowed.discard(suf)
                    removed_suffixes.append(fmt_word(suf))
                else:
                    status = "stuck_repeat_suffix"
                    break
        final_rho = spectral_radius(cur_trans)
        rec = {
            "k": k,
            "mode": "sft_suffix_prune",
            "init_states": init_states,
            "init_rho": round(init_rho, 6),
            "certified": certified,
            "status": status,
            "final_states": len(cur_trans),
            "final_rho": round(final_rho, 6),
            "removed_count": len(removed_suffixes),
            "sample_removed": removed_suffixes[:15],
            "max_subset_pairs": visited,
            "elapsed_sec": round(time.time() - t0, 3),
        }
        if certified and final_rho > 2.0:
            cert_path = OUT_DIR / f"self_certified_sft_k{k}_rho_gt_2.json"
            cert_path.write_text(
                json.dumps({"k": k, "rho": final_rho, "states": len(cur_trans), "trans": cur_trans}, indent=2)
            )
            rec["saved_cert"] = str(cert_path)
        results.append(rec)
        print(
            f"[2A-SFT] k={k}: init={init_states} (rho={init_rho:.5f}) -> "
            f"status={status} certified={certified} final={len(cur_trans)} (rho={final_rho:.5f}) "
            f"removed={len(removed_suffixes)} max_pairs={visited} sec={rec['elapsed_sec']}",
            flush=True,
        )
    return results


def probe_2a_periodic_seed(max_k: int = 7) -> list[dict]:
    """Also test adding a single simple forbidden-word rule: e.g., what happens to pure B-free or BB-free SFTs?"""
    # Check several natural candidate sublanguages over reversed words!
    # For any candidate DFA defined by forbidden short words (length <= 3):
    candidates = {
        "no_B": [(B,)],
        "no_BB": [(B, B)],
        "no_BA": [(B, A)],
        "no_BB_BA": [(B, B), (B, A)],
        "no_AB_BC": [(A, B), (B, C)],
        "no_B_after_A": [(A, B)],
        "no_B_after_C": [(C, B)],
        "no_A_after_B": [(B, A)],
        "no_C_after_B": [(B, C)],
        "only_A_C": [(B,)],
        "no_AA": [(A, A)],
        "no_CC": [(C, C)],
        "no_BBB": [(B, B, B)],
        "no_ABA": [(A, B, A)],
        "no_BAB": [(B, A, B)],
        "no_CBC": [(C, B, C)],
        "no_BC_CA": [(B, C), (C, A)],
    }
    # Remember: in forward words, F_0 is injective on "every B is followed by C" (i.e. NO BA, NO BB, no end B)!
    # In reversed words, that is "no AB, no BB, no start B"!
    out = []
    for name, forb in candidates.items():
        mlen = max(len(w) for w in forb)
        forb_set = set(forb)
        # Build DFA avoiding forb as factors
        states = [()]
        idx = {(): 0}
        trans: dict[int, list[int]] = {}
        q = deque([()])
        while q:
            s = q.popleft()
            si = idx[s]
            row = [-1, -1, -1]
            for y in range(3):
                ext = s + (y,)
                bad = False
                for L in range(1, min(len(ext), mlen) + 1):
                    if ext[-L:] in forb_set:
                        bad = True
                        break
                if bad:
                    continue
                ns = ext[-(mlen - 1) :] if mlen > 1 else ()
                ni = idx.get(ns)
                if ni is None:
                    ni = len(states)
                    idx[ns] = ni
                    states.append(ns)
                    q.append(ns)
                row[y] = ni
            trans[si] = row
        tr, st = trim_dfa(trans, 0)[:2]
        rho = spectral_radius(tr)
        ok, status, cex, vis = check_self_inclusion(tr, st, subset_cap=15000)
        out.append({
            "name": name,
            "states": len(tr),
            "rho": round(rho, 6),
            "certified": ok,
            "status": status,
            "cex": fmt_word(cex) if cex else None,
        })
    return out


def probe_2b_cross_swaps(D_sets: list[set[int]], max_m: int = 13) -> dict:
    """Measure collision losses, odd cross-swap family coverage, and minimal cross-swap suffixes."""
    def unpack_fwd(w: int, L: int) -> tuple[int, ...]:
        rem = w
        out = []
        for _ in range(L):
            rem, d = divmod(rem, 3)
            out.append(d)
        return tuple(reversed(out))

    def pack_fwd(t: tuple[int, ...]) -> int:
        v = 0
        for ch in t:
            v = v * 3 + ch
        return v

    # Catalog minimal cross-swap suffix pairs (s0, s1) of length L=2..6 such that:
    #   F_0(s0) == F_1(s1)  (meaning u ++ s0 in R and u ++ s1 in R => F_0(u) ++ ... in D!)
    # Check both (beta=0 vs beta=1) on same target F_0(s0) == F_1(s1) with headC(0, s0) == 0 and headC(1, s1) == 0
    minimal_pairs = []
    for L in range(2, 7):
        by_f0 = {}
        by_f1 = {}
        for idx_w in range(3**L):
            s = unpack_fwd(idx_w, L)
            f0 = F_fwd(0, s)
            f1 = F_fwd(1, s)
            by_f0.setdefault(f0, []).append(s)
            by_f1.setdefault(f1, []).append(s)
        for img, s0_list in by_f0.items():
            if img not in by_f1:
                continue
            for s0 in s0_list:
                for s1 in by_f1[img]:
                    if s0 == s1:
                        continue
                    # Minimal check: no proper suffix of (s0, s1) already gives identical image pair
                    # (and ignore pairs where first letter of s0 or s1 matches trivially)
                    if s0[0] == s1[0]:
                        continue
                    # Check if same headC(0, s0) == headC(0, s1) so F_0(u) == F_0(u) on shared prefix u!
                    hc0 = 1 if s0[0] == C else 0
                    hc1 = 1 if s1[0] == C else 0
                    if hc0 == hc1 and hc0 == 0 and img[-1] == A:
                        minimal_pairs.append({
                            "len": L,
                            "s0": fmt_word(s0),
                            "s1": fmt_word(s1),
                            "img": fmt_word(img),
                            "s0_packed": pack_fwd(s0),
                            "s1_packed": pack_fwd(s1),
                        })
    # Also check length-by-length collision & recovery stats on D_sets!
    def apply_F(beta: int, x: int, length: int) -> int:
        cur = beta
        res = 0
        rem = x
        p = 1
        for _ in range(length):
            rem, ch = divmod(rem, 3)
            res += PHI[ch][cur] * p
            p *= 3
            cur = 1 if ch == C else 0
        return res

    stats = []
    for m in range(4, min(max_m, len(D_sets) - 1)):
        Dm = D_sets[m]
        Dm1 = D_sets[m + 1]
        F0_Dm = {apply_F(0, x, m) for x in Dm}
        lost = len(Dm) - len(F0_Dm)
        old_new_A = {y * 3 + A for y in F0_Dm}
        old_new_C = {y * 3 + C for y in F0_Dm}
        new_words = Dm1 - old_new_A - old_new_C
        new_A = sum(1 for w in new_words if w % 3 == A)
        new_C = sum(1 for w in new_words if w % 3 == C)
        # Count how many of new_words match F_0(u) A C^{2k-1} {A, C} (the kit's odd cross-swap family!)
        odd_cs_match = 0
        for w in new_words:
            # Check suffix A C^{2k-1} {A, C} for k >= 1 (2k+1 <= m+1)
            last = w % 3
            if last not in (A, C):
                continue
            rem = w // 3
            c_run = 0
            while c_run < m and rem % 3 == C:
                c_run += 1
                rem //= 3
            if c_run >= 1 and (c_run % 2 == 1) and (rem % 3 == A):
                odd_cs_match += 1
        stats.append({
            "m": m,
            "D_m": len(Dm),
            "D_m1": len(Dm1),
            "lost": lost,
            "new_total": len(new_words),
            "new_A": new_A,
            "new_C": new_C,
            "new_over_2lost": round(len(new_words) / (2 * lost), 4) if lost else None,
            "new_A_over_lost": round(new_A / lost, 4) if lost else None,
            "odd_cross_swap_shape_count": odd_cs_match,
            "odd_cross_swap_frac": round(odd_cs_match / len(new_words), 4) if new_words else None,
        })

    return {
        "sample_minimal_pairs_count": len(minimal_pairs),
        "sample_minimal_pairs": minimal_pairs[:20],
        "collision_stats": stats,
    }


def main() -> None:
    t0 = time.time()
    print("=== Option 2: Exact enumeration of R_m and D_m (m=0..14) ===", flush=True)
    enum_res = enumerate_R_and_D(14)
    print(f"Verified K(0..14) and D(0..14) in {enum_res['elapsed_sec']} s", flush=True)

    print("\n=== Probe 2A: Natural candidate sublanguages ===", flush=True)
    nat = probe_2a_periodic_seed()
    for row in nat:
        if row["certified"] or row["rho"] >= 1.8:
            print(f"  {row}", flush=True)

    print("\n=== Probe 2A: Prefix-forbidden self-inclusion pruning (k=1..5) ===", flush=True)
    p2a = probe_2a_self_certified(enum_res["R_final"], 14)

    print("\n=== Probe 2A-SFT: Suffix-forbidden SFT pruning (k=1..6) ===", flush=True)
    p2a_sft = probe_2a_edge_prune_sft(enum_res["R_final"], 14)

    print("\n=== Probe 2B: Cross-swap collision-recovery stats (m=4..13) ===", flush=True)
    p2b = probe_2b_cross_swaps(enum_res["D_sets"], 13)
    for st in p2b["collision_stats"]:
        print(f"  {st}", flush=True)

    out = {
        "total_sec": round(time.time() - t0, 3),
        "K_0_to_14": enum_res["K"],
        "D_0_to_14": enum_res["D"],
        "natural_sublanguages": nat,
        "probe_2a_prefix_prune": p2a,
        "probe_2a_sft_prune": p2a_sft,
        "probe_2b_cross_swaps": p2b,
    }
    out_path = OUT_DIR / "doubles_separation_probe.json"
    out_path.write_text(json.dumps(out, indent=2))
    print(f"\nSaved {out_path} in {out['total_sec']} s", flush=True)


if __name__ == "__main__":
    main()
