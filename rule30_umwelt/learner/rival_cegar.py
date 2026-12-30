"""Co-resident Proposer-vs-Rival CEGAR loops for causal covers and token families."""

from __future__ import annotations

from collections import deque
from math import log2

from ..bridge import (
    TARGET_CHANNEL,
    probe_characteristic_cone,
    probe_seam_futures,
    probe_slot_drive,
    probe_valve_rows,
    step_boundary_transducer,
)
from .quotient_automata import minimize_cover_automaton, synthesize_multitick_tokens


def _has_zero_even_slots(prefix: tuple[int, ...]) -> bool:
    return all(prefix[2 * i] == 0 for i in range(len(prefix) // 2))


def _build_subset_cover_automaton(
    channel_id: str, width: int
) -> tuple[list[int], dict[tuple[int, int], int], float]:
    """Build the reachable subset automaton over width-cell eastern strips."""
    full_mask = (1 << (1 << width)) - 1
    visited: dict[int, int] = {full_mask: 0}
    states: list[int] = [full_mask]
    transitions: dict[tuple[int, int], int] = {}
    queue: deque[int] = deque([full_mask])
    while queue:
        cur = queue.popleft()
        src_id = visited[cur]
        for sym in range(4):
            nxt, valid = step_boundary_transducer(channel_id, width, cur, sym)
            if not valid:
                continue
            if nxt not in visited:
                visited[nxt] = len(states)
                states.append(nxt)
                queue.append(nxt)
            transitions[(src_id, sym)] = visited[nxt]
    # Compute power-iteration spectral growth estimate over transition adjacency
    n = len(states)
    vec = [1.0] * n
    lam = 4.0
    for _ in range(30):
        nxt_vec = [0.0] * n
        for (src, _), dst in transitions.items():
            nxt_vec[src] += vec[dst]
        norm = max(nxt_vec) if nxt_vec else 1.0
        if norm == 0.0:
            lam = 0.0
            break
        lam = norm
        vec = [v / norm for v in nxt_vec]
    return states, transitions, lam


def _automaton_accepts(
    transitions: dict[tuple[int, int], int], word: tuple[int, ...]
) -> bool:
    st = 0
    for sym in word:
        key = (st, sym)
        if key not in transitions:
            return False
        st = transitions[key]
    return True


def _build_naive_prefix_hypothesis(channel_id: str, horizon: int) -> set[tuple[int, ...]]:
    """Naive under-approximate hypothesis formed by fixed-window empirical observations."""
    return probe_seam_futures(channel_id, horizon)


def run_seam_cover_cegar(
    channel_id: str = TARGET_CHANNEL,
    twin_channel: str = "ch_gamma",
    widths: tuple[int, ...] = (2, 3, 4, 5, 6),
    check_horizon: int = 5,
    export_width: int | None = None,
) -> dict[str, object]:
    """CEGAR Loop 1: harden and quotient-minimize causal seam cover grammar.

    Round 0 proposes a naive local n-gram window grammar of length 2. The Rival
    falsifier detects escape traces on horizon 4..check_horizon and spurious
    twin-leakage words from ch_gamma, forcing refinement across subset-cover
    widths followed by iterative partition refinement with union-mask closure.
    """
    real_words = probe_seam_futures(channel_id, check_horizon)
    twin_words = probe_seam_futures(twin_channel, check_horizon)
    history: list[dict[str, object]] = []

    naive_pairs = _build_naive_prefix_hypothesis(channel_id, 2)
    escape_ce = next(
        (
            list(w)
            for w in sorted(real_words)
            if any((w[i], w[i + 1]) not in naive_pairs for i in range(len(w) - 1))
        ),
        None,
    )
    twin_leak_ce = next(
        (
            list(w)
            for w in sorted(twin_words - real_words)
            if all((w[i], w[i + 1]) in naive_pairs for i in range(len(w) - 1))
        ),
        None,
    )
    history.append(
        {
            "round": 0,
            "hypothesis": "naive_2tick_motif",
            "raw_state_count": len(naive_pairs),
            "state_count": len(naive_pairs),
            "growth_base": 4.0,
            "escape_counterexample": escape_ce,
            "twin_leak_counterexample": twin_leak_ce,
            "accepted_all_real": escape_ce is None,
            "inductively_closed": False,
        }
    )

    exp_w = export_width if (export_width is not None and export_width in widths) else widths[-1]
    best_min_states: list[int] = []
    best_min_trans: dict[tuple[int, int], int] = {}
    best_width = widths[0]
    best_lam = 4.0
    exp_states: list[int] = []
    exp_trans: dict[tuple[int, int], int] = {}
    exp_lam = 4.0
    exp_raw_count = 0
    exp_union_closed = False

    for rnd, w in enumerate(widths, start=1):
        raw_states, raw_trans, _ = _build_subset_cover_automaton(channel_id, w)
        minimized = minimize_cover_automaton(channel_id, w, raw_states, raw_trans)
        min_states: list[int] = list(minimized["states"])  # type: ignore[arg-type]
        min_trans: dict[tuple[int, int], int] = dict(minimized["transitions"])  # type: ignore[arg-type]
        lam = float(minimized["growth_base"])  # type: ignore[arg-type]
        union_closed = bool(minimized["union_closed"])

        esc = next(
            (list(wd) for wd in sorted(real_words) if not _automaton_accepts(min_trans, wd)),
            None,
        )
        leak = next(
            (
                list(wd)
                for wd in sorted(twin_words - real_words)
                if _automaton_accepts(min_trans, wd)
            ),
            None,
        )
        history.append(
            {
                "round": rnd,
                "hypothesis": f"quotient_cover_w{w}",
                "width": w,
                "raw_state_count": int(minimized["raw_state_count"]),  # type: ignore[arg-type]
                "state_count": len(min_states),
                "state_reduction_ratio": float(minimized["state_reduction_ratio"]),  # type: ignore[arg-type]
                "transition_count": len(min_trans),
                "union_closed": union_closed,
                "growth_base": round(lam, 5),
                "bits_per_tick": round(log2(lam), 5) if lam > 0 else 0.0,
                "escape_counterexample": esc,
                "twin_leak_counterexample": leak,
                "accepted_all_real": esc is None,
                "inductively_closed": esc is None and union_closed,
            }
        )
        best_min_states = min_states
        best_min_trans = min_trans
        best_width = w
        best_lam = lam
        if w == exp_w:
            exp_states = min_states
            exp_trans = min_trans
            exp_lam = lam
            exp_raw_count = int(minimized["raw_state_count"])  # type: ignore[arg-type]
            exp_union_closed = union_closed

    all_target_3 = probe_seam_futures(channel_id, 3)
    forbidden_3 = sorted(
        list(w)
        for w in probe_seam_futures(twin_channel, 3)
        if w not in all_target_3
    )
    multitick = synthesize_multitick_tokens(best_min_trans, len(best_min_states), (1, 2, 3))

    return {
        "target_channel": channel_id,
        "twin_channel": twin_channel,
        "rounds": history,
        "final_width": best_width,
        "final_state_count": len(best_min_states),
        "final_transition_count": len(best_min_trans),
        "final_growth_base": round(best_lam, 5),
        "final_bits_per_tick": round(log2(best_lam), 5) if best_lam > 0 else 0.0,
        "forbidden_3tick_sample": forbidden_3[:8],
        "multitick_tokens": multitick,
        "export_automaton": {
            "width": exp_w,
            "raw_state_count": exp_raw_count,
            "minimized_state_count": len(exp_states),
            "union_closed": exp_union_closed,
            "states": exp_states,
            "transitions": {f"{s},{sym}": d for (s, sym), d in sorted(exp_trans.items())},
            "growth_base": round(exp_lam, 5),
        },
        "converged": all(
            _automaton_accepts(best_min_trans, wd) for wd in real_words
        ) and exp_union_closed,
        "strictly_below_trivial_4": best_lam < 3.99,
    }


def run_valve_clearing_cegar(
    channel_id: str = TARGET_CHANNEL,
    prefix_half_len: int = 7,
    max_suffix_half_len: int = 12,
) -> dict[str, object]:
    """CEGAR Loop 2: discover absorption collisions and synthesize collision-free family.

    Round 0 tests a naive greedy hypothesis assuming distinct even drive vectors
    produce distinct zero-even-slot prefixes. The Rival actively hunts for an
    absorption collision pair and forces refinement to a verified 1-to-1 cleared family.
    """
    p_len = 2 * prefix_half_len
    history: list[dict[str, object]] = []

    collision_ce: dict[str, object] | None = None
    for total_half in range(3, 8):
        rows = probe_valve_rows(channel_id, total_half)
        seen_by_pref: dict[tuple[int, ...], tuple[int, ...]] = {}
        for row in rows:
            pref = row[:4]
            if pref[0] != 0 or pref[2] != 0:
                continue
            suff_even = tuple(row[i] for i in range(4, len(row), 2))
            if pref in seen_by_pref and seen_by_pref[pref] != suff_even:
                collision_ce = {
                    "total_half_len": total_half,
                    "shared_prefix": list(pref),
                    "drive_a": list(seen_by_pref[pref]),
                    "drive_b": list(suff_even),
                    "row_a_len": len(row),
                }
                break
            seen_by_pref[pref] = suff_even
        if collision_ce is not None:
            break

    history.append(
        {
            "round": 0,
            "hypothesis": "naive_suffix_drive_injective",
            "refuted_by_rival": collision_ce is not None,
            "counterexample": collision_ce,
        }
    )

    target_count = 1 << prefix_half_len
    found: dict[tuple[int, ...], tuple[int, ...]] = {}
    rival_checked = 0
    rival_limit = target_count if target_count <= 32 else 16
    use_slot_drive = channel_id in ("ch_alpha", "ch_beta")

    for d in range(1, max_suffix_half_len + 1):
        if use_slot_drive:
            for mask in range(1 << d):
                drive = tuple((mask >> i) & 1 for i in range(d))
                res = probe_slot_drive(channel_id, prefix_half_len, drive)
                if res["delta"] != 1:
                    continue
                pref = tuple(res["prefix"])  # type: ignore[arg-type]
                if pref in found or not _has_zero_even_slots(pref):
                    continue
                suff = tuple(res["suffix"])  # type: ignore[arg-type]
                if rival_checked < rival_limit and 2 * (prefix_half_len + d) <= 44:
                    chk = probe_characteristic_cone(channel_id, pref, suff)
                    if chk["delta"] != 1:
                        continue
                    rival_checked += 1
                found[pref] = suff
                if len(found) == target_count:
                    break
        else:
            rows = probe_valve_rows(channel_id, prefix_half_len + d)
            for row in rows:
                pref = row[:p_len]
                if pref in found or not _has_zero_even_slots(pref):
                    continue
                suff = row[p_len:]
                chk = probe_characteristic_cone(channel_id, pref, suff)
                if chk["delta"] == 1:
                    found[pref] = suff
                    rival_checked += 1
        history.append(
            {
                "round": d,
                "hypothesis": f"cleared_family_r{prefix_half_len}_d{d}",
                "cleared_count": len(found),
                "target_count": target_count,
                "saturated": len(found) == target_count,
            }
        )
        if len(found) == target_count:
            break

    pairs = [
        {"prefix": list(p), "suffix": list(found[p])}
        for p in sorted(found.keys())
    ]
    return {
        "target_channel": channel_id,
        "prefix_half_len": prefix_half_len,
        "horizon_half_len": prefix_half_len
        + (max(len(x["suffix"]) // 2 for x in pairs) if pairs else 0),
        "rounds": history,
        "absorption_collision_found": collision_ce is not None,
        "collision_counterexample": collision_ce,
        "cleared_count": len(pairs),
        "target_count": target_count,
        "saturated": len(pairs) == target_count,
        "rival_spot_checked": rival_checked,
        "verified_pairs": pairs,
    }
