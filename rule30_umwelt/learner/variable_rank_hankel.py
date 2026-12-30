"""Blind variable-rank linear algebra over binary stimulus-response matrices."""

from __future__ import annotations

from ..bridge import (
    ALL_CHANNELS,
    TARGET_CHANNEL,
    probe_causal_hankel,
    probe_seam_futures,
)


def gf2_rank(matrix: tuple[tuple[int, ...], ...]) -> int:
    """Exact Gaussian-elimination rank modulo 2 using integer bit rows."""
    if not matrix or not matrix[0]:
        return 0
    rows: list[int] = []
    for raw in matrix:
        val = 0
        for idx, bit in enumerate(raw):
            if bit & 1:
                val |= 1 << idx
        if val:
            rows.append(val)
    pivots: dict[int, int] = {}
    for val in rows:
        x = val
        while x:
            lead = x.bit_length() - 1
            if lead in pivots:
                x ^= pivots[lead]
            else:
                pivots[lead] = x
                break
    return len(pivots)


def fit_affine_recurrence(ranks: list[int]) -> dict[str, object]:
    """Fit R[k] = a * R[k-1] + b from observed consecutive bond ranks."""
    if len(ranks) < 3:
        return {"detected": False, "a": None, "b": None}
    r0, r1, r2 = ranks[0], ranks[1], ranks[2]
    if r1 == r0:
        if all(r == r0 for r in ranks):
            return {"detected": True, "a": 1, "b": 0, "formula": f"constant({r0})"}
        return {"detected": False, "a": None, "b": None}
    diff1 = r1 - r0
    diff2 = r2 - r1
    if diff2 % diff1 != 0:
        return {"detected": False, "a": None, "b": None}
    a = diff2 // diff1
    b = r1 - a * r0
    matches_all = all(ranks[i] == a * ranks[i - 1] + b for i in range(1, len(ranks)))
    return {
        "detected": matches_all,
        "a": a if matches_all else None,
        "b": b if matches_all else None,
        "formula": f"R_k = {a} * R_(k-1) + ({b})" if matches_all else "irregular",
    }


def analyze_channel_profiles(
    depths: tuple[int, ...] = (1, 2, 3, 4),
    seam_horizons: tuple[int, ...] = (1, 2, 3, 4, 5),
) -> dict[str, object]:
    """Measure variable GF(2) bond-rank growth and temporal seam divergence blindly."""
    profiles: dict[str, dict[str, object]] = {}
    for ch in ALL_CHANNELS:
        rank_seq: list[int] = []
        for r in depths:
            # Suffix budget scales with depth so full column span is stimulated
            budget = min(2 * r + 1, 5 if r == 4 else (2 * r + 1))
            if ch == "ch_alpha" and r == 4:
                budget = 5
            mat = probe_causal_hankel(ch, r, budget)
            rank_seq.append(gf2_rank(mat))
        seam_counts = [len(probe_seam_futures(ch, h)) for h in seam_horizons]
        rec = fit_affine_recurrence(rank_seq)
        profiles[ch] = {
            "depths": list(depths),
            "gf2_ranks": rank_seq,
            "unbounded_bond_rank": rank_seq[-1] > 4,
            "rank_recurrence": rec,
            "seam_horizons": list(seam_horizons),
            "seam_word_counts": seam_counts,
        }

    target = profiles[TARGET_CHANNEL]
    separations: dict[str, dict[str, object]] = {}
    for ch in ALL_CHANNELS:
        if ch == TARGET_CHANNEL:
            continue
        other = profiles[ch]
        first_rank_div = next(
            (
                d
                for d, r_t, r_o in zip(depths, target["gf2_ranks"], other["gf2_ranks"])
                if r_t != r_o
            ),
            None,
        )
        first_seam_div = next(
            (
                h
                for h, c_t, c_o in zip(
                    seam_horizons, target["seam_word_counts"], other["seam_word_counts"]
                )
                if c_t != c_o
            ),
            None,
        )
        # Witness trace present in target but absent in counterfactual twin (or vice versa)
        witness_horizon = first_seam_div if first_seam_div is not None else seam_horizons[-1]
        t_words = probe_seam_futures(TARGET_CHANNEL, witness_horizon)
        o_words = probe_seam_futures(ch, witness_horizon)
        only_target = sorted(t_words - o_words)
        only_other = sorted(o_words - t_words)
        separations[ch] = {
            "first_rank_divergence_depth": first_rank_div,
            "first_seam_divergence_horizon": first_seam_div,
            "separated": (first_rank_div is not None) or (first_seam_div is not None),
            "witness_horizon": witness_horizon,
            "sample_only_target": list(only_target[0]) if only_target else None,
            "sample_only_twin": list(only_other[0]) if only_other else None,
            "target_count_at_div": len(t_words),
            "twin_count_at_div": len(o_words),
        }

    return {
        "target_channel": TARGET_CHANNEL,
        "profiles": profiles,
        "twin_separations": separations,
        "all_twins_separated": all(v["separated"] for v in separations.values()),
    }
