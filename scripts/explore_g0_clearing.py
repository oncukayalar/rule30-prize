#!/usr/bin/env python3
"""Investigate sw1sh's conjecture: every 2r-cell prefix has an InG0 clearing suffix
of at most 2r - 1 pairs (giving 2^r <= S at N = 3r - 1 for DFAs/UFAs/XorNFAs).
Also check sparse/structured even-zero families for constructive O(r) clearing!
"""
def step_int(x):
    return x ^ ((x >> 1) | (x >> 2))

def apex_int(x, t):
    for _ in range(t):
        x = step_int(x)
    return x & 1

def make_g0_int(d, m):
    """Build 2d-bit LSB-first int for makeG0(listOfBits d m)."""
    w = 0
    for k in range(d - 1, -1, -1):
        a = (m >> k) & 1
        d_sub = d - 1 - k
        b = apex_int(w << 1, d_sub)
        w = a | (b << 1) | (w << 2)
    return w

def odd_apices_int(x, r):
    """Return tuple of apices of odd-indexed suffixes 2j+1 for j=0..r-1 of a 2t-bit row."""
    t = r  # caller supplies suffix len separately via list
    raise NotImplementedError

def g0_suffix_apices(L_bits, r, S_bits, d):
    """Return r-bit mask of apices at odd indices 2j+1 (j=0..r-1) of L++S (total len 2*(r+d))."""
    x = L_bits | (S_bits << (2 * r))
    t = r + d
    mask = 0
    for j in range(r):
        s = t - 1 - j
        if apex_int(x >> (2 * j + 1), s):
            mask |= (1 << j)
    return mask

# 1. For r = 1..4, check solution counts #Phi_L^{-1}(0^r) at d = 2r - 1 and d = 2r!
print("=== 1. Clearing solution counts at d = 2r - 1 (and exact max d) ===")
for r in range(1, 5):
    d = 2 * r - 1
    g0_d = [make_g0_int(d, m) for m in range(1 << d)]
    # Precompute for each prefix L the min solution count at d = 2r - 1
    counts = []
    zeros_at_d = 0
    min_cnt = 1 << 30
    min_L = None
    # Note: top bit L[0] doesn't affect odd suffixes >= 1! So only 2^(2r-1) matter!
    for lmask in range(1 << (2 * r - 1)):
        L = lmask << 1  # bit 0 = 0
        cnt = 0
        for S in g0_d:
            if g0_suffix_apices(L, r, S, d) == 0:
                cnt += 1
        counts.append(cnt)
        if cnt == 0:
            zeros_at_d += 1
        if cnt < min_cnt:
            min_cnt = cnt
            min_L = [(L >> i) & 1 for i in range(2 * r)]
    print(f"r={r}, d={d} (2^d={1<<d}, expected 2^(d-r)={1<<(d-r)}): zeros={zeros_at_d}, min_cnt={min_cnt}, max_cnt={max(counts)}, avg={sum(counts)/len(counts):.2f}, min_L={min_L}")

# 2. Check EVEN-ZERO prefixes with ALL-WHITE suffix except last few bits, AND sparse odd masks!
print("\n=== 2. Minimum clearing suffix d for special families of even-zero prefixes ===")
for r in range(1, 9):
    # Test single-black odd prefix e_q (bit 2q+1 = 1, all else 0)
    max_single = 0
    single_ds = []
    for q in range(r):
        L = 1 << (2 * q + 1)
        found = None
        for d in range(0, 2 * r + 1):
            for m in range(1 << d):
                S = make_g0_int(d, m)
                if g0_suffix_apices(L, r, S, d) == 0:
                    found = (d, m)
                    break
            if found is not None:
                break
        single_ds.append(found[0] if found else -1)
        if found and found[0] > max_single:
            max_single = found[0]
    # Also test alternating all-ones odd mask: L = sum_{q=0}^{r-1} 2^(2q+1)
    L_all = sum(1 << (2 * q + 1) for q in range(r))
    all_found = None
    for d in range(0, min(2 * r + 1, 14)):
        for m in range(1 << d):
            S = make_g0_int(d, m)
            if g0_suffix_apices(L_all, r, S, d) == 0:
                all_found = (d, m)
                break
        if all_found is not None:
            break
    print(f"r={r}: single-black d(q)={single_ds}, all-odd-1 d={all_found}")

# 3. ANF / structure of clearing map Phi_L(e) for r=2, d=3 and r=3, d=5!
print("\n=== 3. Exact trailing-all-zeros clearing? Check how many black bits S needs! ===")
for r in range(1, 6):
    # Check for even-zero prefix L, minimum Hamming weight of ev in makeG0(ev) to clear!
    d = 2 * r - 1
    if r == 5:
        d = 9
    # Only check small ev patterns with <= 3 ones
    cands = []
    for w in range(0, 4):
        if w == 0:
            cands.append((0, 0))
        elif w == 1:
            for a in range(d):
                cands.append((1, 1 << a))
        elif w == 2:
            for a in range(d):
                for b in range(a + 1, d):
                    cands.append((2, (1 << a) | (1 << b)))
        elif w == 3:
            for a in range(d):
                for b in range(a + 1, d):
                    for c in range(b + 1, d):
                        cands.append((3, (1 << a) | (1 << b) | (1 << c)))
    g0_cands = [(wt, m, make_g0_int(d, m)) for wt, m in cands]
    if r <= 4:
        # Check all 2^r even-zero prefixes!
        cleared_by_wt = {0: 0, 1: 0, 2: 0, 3: 0, -1: 0}
        for om in range(1 << r):
            L = sum(((om >> q) & 1) << (2 * q + 1) for q in range(r))
            best = -1
            for wt, m, S in g0_cands:
                if g0_suffix_apices(L, r, S, d) == 0:
                    best = wt
                    break
            cleared_by_wt[best] += 1
        print(f"r={r}, d={d}: 2^r even-zero prefixes cleared by ev weight <=3: {cleared_by_wt}")

# 4. Check: does every L in {0,1}^(2r) have a clearing suffix whose TOP cell at t = r+d-1 works via local step?
# Specifically, for the hard L's at r=1..4, check their step-by-step row L_next = stepRow(L)
print("\n=== 4. Induction idea: what is step(L) for the shortest clearing suffix? ===")
for r in range(2, 6):
    # Check if for a SINGLE suffix bit appended: L ++ [a, b] has (L ++ [a, b]) of len 2(r+1),
    # wait: prepending [a, b] to S means L ++ [a, b] ++ S_rest!
    # So appending 1 pair [a, b] (with a, b in G0? No, a, b chosen so apex(a::b::S)...) reduces r by 1!
    # Wait: check ONE step of evolution:
    # For any even row w = L ++ S of len 2t:
    #   delta(w) = 1 iff apex(w.drop(2j+1)) = 0 for all j=0..t-1.
    #   And apex(w.drop(2j+1)) = topCell(t-1-j, (stepRow w).drop(2j)) ... wait:
    #   in stepRow w (len 2t-2), the indices 2j are EVEN, NOT odd!
    # Check for r=1..4: among all L in {0,1}^(2r), does there ALWAYS exist (a, b) such that
    # apex(L_suffix ++ [a, b]) ... no, let's check max over L of min d such that L ++ makeG0(ev_d) in G0
    # RESTRICTED to ev = 0^d (all-white suffix)? No, we know that fails!
    # Check RESTRICTED to S having ONLY ev_0, ev_1, ... with trailing zeros: ev = [x_0, ..., x_{m-1}, 0, ..., 0]!
    max_support = 0
    for lmask in range(1 << (2 * r - 1)):
        L = lmask << 1
        d = 2 * r - 1
        if r == 5:
            break
        best_sup = 99
        for m in range(1 << d):
            S = make_g0_int(d, m)
            if g0_suffix_apices(L, r, S, d) == 0:
                sup = m.bit_length()
                if sup < best_sup:
                    best_sup = sup
        if best_sup > max_support:
            max_support = best_sup
    if r <= 4:
        print(f"r={r}, d={2*r-1}: max over all L of min support(ev) (highest 1-bit index + 1) = {max_support}")
PY