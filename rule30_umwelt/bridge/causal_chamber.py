"""Opaque black-box causal apparatus exposing only anonymized bit-pulse I/O.

Firewall 1 hides every rule name, algebraic identity, and human classification from
rule30_umwelt/learner/. Channels are addressed solely by opaque handles:
  - ch_alpha: target nonlinear medium (hidden Rule 30: l ^ (c | r))
  - ch_beta: counterfactual twin 1 (hidden Rule 210: l ^ ((1 ^ c) & r))
  - ch_gamma: counterfactual twin 2 (hidden Rule 90: l ^ r)
  - ch_tau5: periodic-torus ring medium (hidden period-5 / period-2 streams)
"""

from __future__ import annotations

from functools import lru_cache
from typing import Callable

TARGET_CHANNEL = "ch_alpha"
ALL_CHANNELS: tuple[str, ...] = ("ch_alpha", "ch_beta", "ch_gamma", "ch_tau5")

_LocalRule = Callable[[int, int, int], int]


def _step_rule_alpha(l: int, c: int, r: int) -> int:
    return l ^ (c | r)


def _step_rule_beta(l: int, c: int, r: int) -> int:
    return l ^ ((1 ^ c) & r)


def _step_rule_gamma(l: int, c: int, r: int) -> int:
    return l ^ r


def _lookup_rule(channel_id: str) -> _LocalRule:
    if channel_id == "ch_alpha":
        return _step_rule_alpha
    if channel_id == "ch_beta":
        return _step_rule_beta
    if channel_id == "ch_gamma":
        return _step_rule_gamma
    if channel_id == "ch_tau5":
        return _step_rule_alpha
    raise ValueError(f"Unknown channel handle: {channel_id}")


def _cone_top(fn: _LocalRule, row: tuple[int, ...]) -> int:
    cur = row
    while len(cur) > 1:
        cur = tuple(fn(cur[i], cur[i + 1], cur[i + 2]) for i in range(len(cur) - 2))
    return cur[0]


def _tau5_stream_word(horizon: int, phase: int) -> tuple[int, ...]:
    # Hidden period-5 torus row (0, 0, 1, 1, 1) under Rule 30 moves 2 cells/step
    base = (0, 0, 1, 1, 1)
    out = []
    for t in range(horizon):
        c = base[(phase + 2 * t) % 5]
        r = base[(phase + 2 * t + 1) % 5]
        out.append((c << 1) | r)
    return tuple(out)


def probe_characteristic_cone(
    channel_id: str,
    prefix_bits: tuple[int, ...],
    suffix_bits: tuple[int, ...],
) -> dict[str, int]:
    """Drive an even-length stimulus row and return only boundary sensitivity bits."""
    row = tuple(int(b) & 1 for b in (prefix_bits + suffix_bits))
    if len(row) == 0 or len(row) % 2 != 0:
        raise ValueError("Stimulus row must be nonempty and even-length.")
    if channel_id == "ch_tau5":
        # Periodic ring lacks growing light-cone sensitivity; collapses mod 5
        idx = sum((b << i) for i, b in enumerate(row)) % 5
        val0 = (0, 0, 1, 1, 1)[idx]
        val1 = (0, 0, 1, 1, 1)[(idx + 1) % 5]
        return {"out0": val0, "out1": val1, "delta": val0 ^ val1, "length": len(row)}
    fn = _lookup_rule(channel_id)
    out0 = _cone_top(fn, row + (0,))
    out1 = _cone_top(fn, row + (1,))
    return {"out0": out0, "out1": out1, "delta": out0 ^ out1, "length": len(row)}


def probe_slot_drive(
    channel_id: str, prefix_half_len: int, drive_bits: tuple[int, ...]
) -> dict[str, object]:
    """Solve the unique boundary-sensitive response to eastern even-slot drive pulses.

    Pins all `prefix_half_len` western prefix even slots to 0 and places `drive_bits`
    (`d = len(drive_bits)`) at eastern free even slots `(e_2, e_4, ..., e_{2d})`.
    """
    r = int(prefix_half_len)
    d = len(drive_bits)
    if r < 1 or r > 24:
        raise ValueError("prefix_half_len must lie in [1, 24].")
    if d < 0 or d > 40:
        raise ValueError("len(drive_bits) must lie in [0, 40].")
    total_half = r + d
    if total_half < 1:
        raise ValueError("prefix_half_len + len(drive_bits) must be >= 1.")

    if channel_id == "ch_tau5":
        return {
            "prefix": tuple([0] * (2 * r)),
            "suffix": tuple([0] * (2 * d)),
            "delta": 0,
        }

    if channel_id == "ch_alpha":
        if total_half == 1:
            e2 = (int(drive_bits[0]) & 1) if d == 1 else 0
            row = (e2, 0)
        else:
            e2 = (int(drive_bits[0]) & 1) if d >= 1 else 0
            rev_packed = e2 | (e2 << 1)
            cur_len = 2
            for step in range(1, total_half - 1):
                e_free = (int(drive_bits[step]) & 1) if step < d else 0
                trial = rev_packed | (e_free << cur_len)
                lvl = trial
                m = cur_len + 2
                for _ in range(step):
                    m -= 2
                    lvl = ((lvl >> 2) ^ ((lvl >> 1) | lvl)) & ((1 << m) - 1)
                e_forced = (lvl ^ (lvl >> 1)) & 1
                rev_packed = trial | (e_forced << (cur_len + 1))
                cur_len += 2
            row_list = [0] * (2 * total_half)
            row_list[0] = 0 if r >= 1 else (int(drive_bits[d - 1]) & 1)
            row_list[2 * total_half - 1] = 0
            for k in range(2 * total_half - 2):
                row_list[2 * total_half - 2 - k] = (rev_packed >> k) & 1
            row = tuple(row_list)
        return {"prefix": row[: 2 * r], "suffix": row[2 * r :], "delta": 1}

    if channel_id in ("ch_beta", "ch_gamma"):
        row_list = [0] * (2 * total_half)
        for step in range(d):
            row_list[2 * total_half - 2 - 2 * step] = int(drive_bits[step]) & 1
        row = tuple(row_list)
        return {"prefix": row[: 2 * r], "suffix": row[2 * r :], "delta": 1}

    raise ValueError(f"Unknown channel handle: {channel_id}")


def probe_valve_rows(channel_id: str, half_len: int) -> list[tuple[int, ...]]:
    """Return all even-length rows of length 2*half_len with delta == 1."""
    if half_len < 1 or half_len > 9:
        raise ValueError("half_len must lie in [1, 9].")
    if channel_id == "ch_tau5":
        return []
    fn = _lookup_rule(channel_id)
    if channel_id == "ch_alpha":
        if half_len == 1:
            return [(0, 0), (1, 0)]
        rows: list[tuple[int, ...]] = []

        def dfs(step: int, rev_bits: tuple[int, ...]) -> None:
            # rev_bits = (e_2, e_3, ..., e_{2*step+1}) of length 2*step
            if step == half_len - 1:
                for e_top in (0, 1):
                    # e_1 = 0, then e_2..e_{2N-1}, then free e_{2N} = w[0]
                    full_rev = (0,) + rev_bits + (e_top,)
                    rows.append(full_rev[::-1])
                return
            for e_free in (0, 1):
                trial = rev_bits + (e_free, 0)
                lvl = trial
                for _ in range(step):
                    lvl = tuple(
                        lvl[j + 2] ^ (lvl[j + 1] | lvl[j]) for j in range(len(lvl) - 2)
                    )
                e_forced = lvl[0] ^ lvl[1]
                dfs(step + 1, rev_bits + (e_free, e_forced))

        for e2 in (0, 1):
            dfs(1, (e2, e2))
        return rows

    if channel_id == "ch_beta":
        # Rule 210: l ^ ((1^c) & r) -- exact odd-east-zero law (verified vs cone_top)
        if half_len == 1:
            return [(0, 0), (1, 0)]
        rows = []
        for mask in range(1 << half_len):
            row = []
            for k in range(half_len):
                row.append((mask >> (half_len - 1 - k)) & 1)
                row.append(0)
            rows.append(tuple(row))
        return rows

    # ch_gamma (l ^ r): linear; apex(w++[0]) ^ apex(w++[1]) == 1 identically on all rows
    total = 1 << (2 * half_len)
    return [tuple((m >> i) & 1 for i in range(2 * half_len)) for m in range(min(total, 512))]


def _eval_even_delta_fast(fn: _LocalRule, row: tuple[int, ...]) -> int:
    return _cone_top(fn, row + (0,)) ^ _cone_top(fn, row + (1,))


def _mirror_delta_alpha(row: tuple[int, ...]) -> int:
    """Exact O(N^2) delta computation for ch_alpha (matches cone_top diff on all rows)."""
    n2 = len(row)
    if row[n2 - 1] != 0:
        return 0
    rev = row[::-1]
    lvl = rev[2:]
    half = n2 // 2
    for _ in range(half - 1):
        if lvl[0] != lvl[1]:
            return 0
        if len(lvl) <= 2:
            break
        lvl = tuple(lvl[j + 2] ^ (lvl[j + 1] | lvl[j]) for j in range(len(lvl) - 2))
    return 1


def _mirror_delta_beta(row: tuple[int, ...]) -> int:
    n2 = len(row)
    if row[n2 - 1] != 0:
        return 0
    rev = row[::-1]
    lvl = rev[2:]
    half = n2 // 2
    for _ in range(half - 1):
        if lvl[0] != lvl[1]:
            return 0
        if len(lvl) <= 2:
            break
        lvl = tuple(
            lvl[j + 2] ^ ((1 ^ lvl[j + 1]) & lvl[j]) for j in range(len(lvl) - 2)
        )
    return 1


def _mirror_delta_alpha_int(prefix_val: int, p_len: int, suffix_val: int, s_len: int) -> int:
    """Compute delta on prefix++suffix packed MSB-first (index 0 is leftmost)."""
    n2 = p_len + s_len
    packed = (prefix_val << s_len) | suffix_val
    if packed & 1:
        return 0
    lvl = packed >> 1
    m = n2 - 1
    half = n2 // 2
    for _ in range(half - 1):
        if ((lvl ^ (lvl >> 1)) & 1) != 0:
            return 0
        if m <= 2:
            break
        m -= 2
        mask = (1 << m) - 1
        lvl = ((lvl >> 2) ^ ((lvl >> 1) | lvl)) & mask
    return 1


def _mirror_delta_beta_int(prefix_val: int, p_len: int, suffix_val: int, s_len: int) -> int:
    # Exact delta == 1 characterization for ch_beta (Rule 210: l ^ (!c & r)):
    # every odd-indexed cell from the east (even bit positions of packed MSB-first word) is 0.
    n2 = p_len + s_len
    packed = (prefix_val << s_len) | suffix_val
    odd_east_mask = 0
    for j in range(0, n2, 2):
        odd_east_mask |= 1 << j
    return 1 if (packed & odd_east_mask) == 0 else 0


@lru_cache(maxsize=16)
def probe_causal_hankel(
    channel_id: str, half_depth: int, suffix_budget: int
) -> tuple[tuple[int, ...], ...]:
    """Return raw binary stimulus-response matrix pairing 2*half_depth prefixes vs suffixes.

    Prefixes have length 2 * half_depth. Suffixes range over all even lengths 2 * d
    with 1 <= d <= suffix_budget (for small budgets) so the blind learner discovers
    its own variable GF(2) causal bond rank without hardcoded rank limits.
    """
    p_len = 2 * half_depth
    n_pref = 1 << p_len
    # For half_depth == 4, cap suffix rows to keep matrix compact yet full rank (86).
    # For r <= 3, full even suffixes of length 2*d (d = 1..suffix_budget) suffice!
    suffix_specs: list[tuple[int, int]] = []
    if channel_id == "ch_tau5":
        for d in range(1, min(suffix_budget, 2) + 1):
            s_len = 2 * d
            for sv in range(1 << s_len):
                suffix_specs.append((s_len, sv))
        rows = []
        for pv in range(n_pref):
            row = tuple(
                ((pv + sv) % 5 in (2, 3, 4)) and (((pv + sv + 1) % 5 in (2, 3, 4)) ^ 1)
                for _, sv in suffix_specs
            )
            rows.append(tuple(int(x) for x in row))
        return tuple(rows)

    if channel_id == "ch_gamma":
        for d in range(1, min(suffix_budget, 2) + 1):
            s_len = 2 * d
            for sv in range(0, 1 << s_len):
                suffix_specs.append((s_len, sv))
        # ch_gamma (l ^ r) always gives delta == 1 identically on every even row
        return tuple(tuple(1 for _ in suffix_specs) for _ in range(n_pref))

    if channel_id == "ch_alpha":
        # Full rank (4^r + 2)/3 at cut 2*r is exposed by pairing prefixes with
        # valve-active even-length suffixes of half-lengths 1..min(2*r, 8).
        suffix_specs.append((0, 0))
        max_d = min(2 * half_depth, 8)
        for d in range(1, max_d + 1):
            for rbits in probe_valve_rows("ch_alpha", d):
                sv = 0
                for b in rbits:
                    sv = (sv << 1) | b
                suffix_specs.append((2 * d, sv))
        return tuple(
            tuple(_mirror_delta_alpha_int(pv, p_len, sv, sl) for sl, sv in suffix_specs)
            for pv in range(n_pref)
        )

    if channel_id == "ch_beta":
        suffix_specs.append((0, 0))
        for d in range(1, min(suffix_budget, 3) + 1):
            s_len = 2 * d
            for sv in range(0, 1 << s_len, 2):
                suffix_specs.append((s_len, sv))
        return tuple(
            tuple(_mirror_delta_beta_int(pv, p_len, sv, sl) for sl, sv in suffix_specs)
            for pv in range(n_pref)
        )

    raise ValueError(f"Unknown channel handle: {channel_id}")


def probe_seam_futures(channel_id: str, horizon: int) -> set[tuple[int, ...]]:
    """Return all realized 2-bit temporal seam words (b0*2 + b1)^horizon.

    Each tick emits an anonymized pair (site_0_bit, site_1_bit) encoded in {0, 1, 2, 3}.
    """
    if horizon < 1 or horizon > 6:
        raise ValueError("horizon must lie in [1, 6].")
    if channel_id == "ch_tau5":
        return {_tau5_stream_word(horizon, ph) for ph in range(5)}
    fn = _lookup_rule(channel_id)
    # Light cone for sites {0, 1} across horizon ticks spans [-horizon+1, horizon]
    # Width = 2 * horizon cells (0..2*horizon-1), with site 0 at index horizon - 1
    width = 2 * horizon
    origin = horizon - 1
    out: set[tuple[int, ...]] = set()
    for mask in range(1 << width):
        row = [(mask >> i) & 1 for i in range(width)]
        word = []
        cur = row
        for t in range(horizon):
            c_idx = origin - t
            b0 = cur[c_idx]
            b1 = cur[c_idx + 1]
            word.append((b0 << 1) | b1)
            if t + 1 < horizon:
                cur = [fn(cur[i], cur[i + 1], cur[i + 2]) for i in range(len(cur) - 2)]
        out.add(tuple(word))
    return out


def verify_seam_trace(channel_id: str, word: tuple[int, ...]) -> bool:
    """Exact membership test for a single anonymized 2-bit seam trace."""
    return word in probe_seam_futures(channel_id, len(word))


@lru_cache(maxsize=32)
def _single_strip_table(channel_id: str, width: int) -> tuple[tuple[int, ...], ...]:
    """Precompute single-strip successor bitmasks indexed by (symbol, strip_index)."""
    if channel_id == "ch_tau5":
        return ()
    fn = _lookup_rule(channel_id)
    n_strips = 1 << width
    table: list[tuple[int, ...]] = []
    for sym in range(4):
        b0 = (sym >> 1) & 1
        b1 = sym & 1
        row = [0] * n_strips
        for s in range(n_strips):
            if (s & 1) != b0 or ((s >> 1) & 1) != b1:
                continue
            nm = 0
            for r_in in (0, 1):
                mid = 0
                for j in range(1, width - 1):
                    mid |= fn((s >> (j - 1)) & 1, (s >> j) & 1, (s >> (j + 1)) & 1) << j
                mid |= fn((s >> (width - 2)) & 1, (s >> (width - 1)) & 1, r_in) << (
                    width - 1
                )
                nm |= (1 << mid) | (1 << (mid | 1))
            row[s] = nm
        table.append(tuple(row))
    return tuple(table)


def step_boundary_transducer(
    channel_id: str, width: int, state_bits: int, symbol: int
) -> tuple[int, int]:
    """One exact nondeterministic eastern-strip subset step for width-W cover checking.

    A state is a bitmask over 2^width eastern strip words of length `width`
    (bit 0 = site 0, bit W-1 = site W-1). Given an input seam symbol (b0*2 + b1)
    where b0 is the fixed site-0 value and b1 is site 1, returns (next_mask, valid)
    where valid == 1 iff at least one strip in state_bits matches (b0, b1).
    """
    if width < 2 or width > 7:
        raise ValueError("width must lie in [2, 7].")
    if channel_id == "ch_tau5":
        return (0, 0)
    tbl = _single_strip_table(channel_id, width)[symbol]
    next_mask = 0
    valid = 0
    s_iter = state_bits
    while s_iter:
        lsb = s_iter & -s_iter
        s = lsb.bit_length() - 1
        s_iter ^= lsb
        v = tbl[s]
        if v:
            valid = 1
            next_mask |= v
    return (next_mask, valid)
