"""Blind bisimulation quotient minimization and multi-tick macro-token analysis."""

from __future__ import annotations

from ..bridge import step_boundary_transducer


def _spectral_growth_base(
    n_states: int, transitions: dict[tuple[int, int], int], rounds: int = 60
) -> float:
    """Estimate dominant transition growth base via power iteration."""
    if n_states <= 0:
        return 0.0
    vec = [1.0] * n_states
    lam = 4.0
    for _ in range(rounds):
        nxt_vec = [0.0] * n_states
        for (src, _), dst in transitions.items():
            nxt_vec[src] += vec[dst]
        norm = max(nxt_vec) if nxt_vec else 0.0
        if norm == 0.0:
            return 0.0
        lam = norm
        vec = [v / norm for v in nxt_vec]
    return lam


def minimize_cover_automaton(
    channel_id: str,
    width: int,
    states: list[int],
    transitions: dict[tuple[int, int], int],
) -> dict[str, object]:
    """Run iterative partition refinement and verify union-mask inductive closure.

    Merges states with identical future-acceptance signatures, remaps class IDs so
    start state 0 stays at quotient state 0, takes bitwise union masks per class,
    and checks closure of every quotient transition against the black-box transducer.
    """
    n = len(states)
    part = [0] * n
    prev_classes = 1
    while True:
        sigs: dict[tuple[int, ...], int] = {}
        new_part = [0] * n
        for s in range(n):
            sig = tuple(
                part[transitions[(s, sym)]] if (s, sym) in transitions else -1
                for sym in range(4)
            )
            if sig not in sigs:
                sigs[sig] = len(sigs)
            new_part[s] = sigs[sig]
        part = new_part
        if len(sigs) == prev_classes:
            break
        prev_classes = len(sigs)

    remap: dict[int, int] = {}
    for s in range(n):
        c = part[s]
        if c not in remap:
            remap[c] = len(remap)
    part = [remap[c] for c in part]
    k_min = len(remap)

    union_masks = [0] * k_min
    min_trans: dict[tuple[int, int], int] = {}
    for s in range(n):
        c = part[s]
        union_masks[c] |= states[s]
        for sym in range(4):
            if (s, sym) in transitions:
                min_trans[(c, sym)] = part[transitions[(s, sym)]]

    union_closed = True
    for c in range(k_min):
        um = union_masks[c]
        for sym in range(4):
            nxt, valid = step_boundary_transducer(channel_id, width, um, sym)
            if valid:
                dst = min_trans.get((c, sym))
                if dst is None or (nxt & union_masks[dst]) != nxt:
                    union_closed = False

    lam = _spectral_growth_base(k_min, min_trans)
    return {
        "raw_state_count": n,
        "minimized_state_count": k_min,
        "state_reduction_ratio": round(1.0 - (k_min / n), 5) if n > 0 else 0.0,
        "states": union_masks,
        "transitions": min_trans,
        "growth_base": lam,
        "union_closed": union_closed,
    }


def synthesize_multitick_tokens(
    transitions: dict[tuple[int, int], int],
    n_states: int,
    block_lengths: tuple[int, ...] = (1, 2, 3),
) -> dict[str, object]:
    """Count admissible L-tick seam macro-tokens across the quotient automaton."""
    adj: list[list[int]] = [[] for _ in range(n_states)]
    for (src, _), dst in transitions.items():
        if 0 <= src < n_states:
            adj[src].append(dst)

    by_len: dict[str, dict[str, object]] = {}
    for blk_len in block_lengths:
        counts = [1] * n_states
        for _ in range(blk_len):
            nxt = [0] * n_states
            for s in range(n_states):
                nxt[s] = sum(counts[d] for d in adj[s])
            counts = nxt
        count0 = counts[0] if n_states > 0 else 0
        max_b = max(counts) if counts else 0
        by_len[str(blk_len)] = {
            "admissible_from_start": count0,
            "trivial_cap": 4**blk_len,
            "max_state_branching": max_b,
            "effective_base": round(max_b ** (1.0 / blk_len), 5) if max_b > 0 else 0.0,
        }
    return {"by_block_length": by_len}
