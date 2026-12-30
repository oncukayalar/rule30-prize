"""Emergent causal token grammar synthesis from anonymous sensitivity probes."""

from __future__ import annotations

from dataclasses import dataclass

from ..bridge import (
    TARGET_CHANNEL,
    probe_characteristic_cone,
    probe_slot_drive,
    probe_valve_rows,
)


@dataclass(frozen=True)
class TokenGrammar:
    """Compact learned description of a free-slot branching generator."""

    name: str
    half_len: int
    free_slot_branching: int
    total_valid_rows: int
    zero_even_prefix_half_len: int
    cleared_prefixes: tuple[tuple[int, ...], ...]
    suffix_by_prefix: dict[tuple[int, ...], tuple[int, ...]]
    corridor_rule: str

    def to_dict(self) -> dict[str, object]:
        return {
            "name": self.name,
            "half_len": self.half_len,
            "free_slot_branching": self.free_slot_branching,
            "total_valid_rows": self.total_valid_rows,
            "zero_even_prefix_half_len": self.zero_even_prefix_half_len,
            "cleared_prefix_count": len(self.cleared_prefixes),
            "sample_pairs": [
                {"prefix": list(p), "suffix": list(self.suffix_by_prefix[p])}
                for p in self.cleared_prefixes[:8]
            ],
            "corridor_rule": self.corridor_rule,
        }


def _has_zero_even_slots(prefix: tuple[int, ...]) -> bool:
    return all(prefix[2 * i] == 0 for i in range(len(prefix) // 2))


def synthesize_valve_grammar(
    channel_id: str = TARGET_CHANNEL,
    prefix_half_len: int = 5,
    max_suffix_half_len: int = 9,
) -> TokenGrammar:
    """Discover the deterministic 2-branch generator law and zero-even-slot clearings."""
    counts = [len(probe_valve_rows(channel_id, n)) for n in (1, 2, 3, 4)]
    branching = counts[1] // counts[0] if counts[0] > 0 else 0

    suffix_by_prefix: dict[tuple[int, ...], tuple[int, ...]] = {}
    target_count = 1 << prefix_half_len
    use_slot_drive = channel_id in ("ch_alpha", "ch_beta")

    for d in range(1, max_suffix_half_len + 1):
        if use_slot_drive:
            for mask in range(1 << d):
                drive = tuple((mask >> i) & 1 for i in range(d))
                res = probe_slot_drive(channel_id, prefix_half_len, drive)
                if res["delta"] != 1:
                    continue
                pref = tuple(res["prefix"])  # type: ignore[arg-type]
                if pref in suffix_by_prefix or not _has_zero_even_slots(pref):
                    continue
                suff = tuple(res["suffix"])  # type: ignore[arg-type]
                if 2 * (prefix_half_len + d) <= 24:
                    chk = probe_characteristic_cone(channel_id, pref, suff)
                    if chk["delta"] != 1:
                        continue
                suffix_by_prefix[pref] = suff
                if len(suffix_by_prefix) == target_count:
                    break
        else:
            p_len = 2 * prefix_half_len
            rows = probe_valve_rows(channel_id, prefix_half_len + d)
            for row in rows:
                pref = row[:p_len]
                if not _has_zero_even_slots(pref) or pref in suffix_by_prefix:
                    continue
                suff = row[p_len:]
                chk = probe_characteristic_cone(channel_id, pref, suff)
                if chk["delta"] == 1:
                    suffix_by_prefix[pref] = suff
        if len(suffix_by_prefix) == target_count:
            break

    cleared = tuple(sorted(suffix_by_prefix.keys()))
    return TokenGrammar(
        name="two_branch_slot_transducer_v2",
        half_len=prefix_half_len + max_suffix_half_len,
        free_slot_branching=branching,
        total_valid_rows=counts[-1],
        zero_even_prefix_half_len=prefix_half_len,
        cleared_prefixes=cleared,
        suffix_by_prefix=suffix_by_prefix,
        corridor_rule="T_free(e_2s) -> forced_odd = L_s[0] xor L_s[1]; e_1 = 0",
    )


def _odd_slots(prefix: tuple[int, ...]) -> tuple[int, ...]:
    return tuple(prefix[2 * i + 1] for i in range(len(prefix) // 2))


def discover_sparse_pulse_scaling(
    channel_id: str = TARGET_CHANNEL,
    radii: tuple[int, ...] = (4, 6, 8, 10, 12, 14, 16),
) -> dict[str, object]:
    """Probe 1-pulse and 2-pulse slot drives to uncover super-linear clearing growth."""
    scan_r = 10
    scan_d = 16
    zero_res = probe_slot_drive(channel_id, scan_r, (0,) * scan_d)
    zero_odds = _odd_slots(tuple(zero_res["prefix"]))  # type: ignore[arg-type]

    silent_single_pulses: list[int] = []
    delayed_landmark_pulses: list[dict[str, int]] = []
    single_odds: dict[int, tuple[int, ...]] = {}
    for p in range(scan_d):
        drv = tuple(1 if i == p else 0 for i in range(scan_d))
        res = probe_slot_drive(channel_id, scan_r, drv)
        odds = _odd_slots(tuple(res["prefix"]))  # type: ignore[arg-type]
        single_odds[p] = odds
        if p < 12 and odds == zero_odds:
            silent_single_pulses.append(p)
        if p % 4 == 3 and odds != zero_odds:
            first_on = next((idx for idx, b in enumerate(odds) if b == 1), -1)
            delayed_landmark_pulses.append(
                {"pulse_index": p, "first_active_prefix_slot": first_on}
            )

    extinguishing_pulse_pairs: list[list[int]] = []
    for p in range(1, 10):
        if single_odds[p] == zero_odds:
            continue
        for q in range(p + 1, 10):
            drv = tuple(1 if i in (p, q) else 0 for i in range(scan_d))
            res = probe_slot_drive(channel_id, scan_r, drv)
            odds = _odd_slots(tuple(res["prefix"]))  # type: ignore[arg-type]
            if odds == zero_odds:
                extinguishing_pulse_pairs.append([p, q])

    scaling_rows: list[dict[str, object]] = []
    rival_verified_pairs: list[dict[str, object]] = []
    for r in radii:
        d = 2 * r
        horizon = r + d
        linear_base = (horizon + 1) // 2
        seen: set[tuple[int, ...]] = set()
        r0 = probe_slot_drive(channel_id, r, (0,) * d)
        seen.add(tuple(r0["prefix"]))  # type: ignore[arg-type]
        for p in range(d):
            drv = tuple(1 if i == p else 0 for i in range(d))
            rp = probe_slot_drive(channel_id, r, drv)
            seen.add(tuple(rp["prefix"]))  # type: ignore[arg-type]
        le1_count = len(seen)
        sample_candidates: list[tuple[tuple[int, ...], tuple[int, ...], list[int]]] = []
        for p in range(d):
            for q in range(p + 1, d):
                drv = tuple(1 if i in (p, q) else 0 for i in range(d))
                rpq = probe_slot_drive(channel_id, r, drv)
                pref = tuple(rpq["prefix"])  # type: ignore[arg-type]
                if pref not in seen:
                    seen.add(pref)
                    if r == 6 and len(sample_candidates) < 8:
                        suff = tuple(rpq["suffix"])  # type: ignore[arg-type]
                        sample_candidates.append((pref, suff, [p, q]))
        le2_count = len(seen)
        scaling_rows.append(
            {
                "prefix_half_len": r,
                "suffix_half_len": d,
                "horizon_half_len": horizon,
                "linear_baseline": linear_base,
                "le1_pulse_count": le1_count,
                "le2_pulse_count": le2_count,
                "gain_over_linear": round(le2_count / linear_base, 3),
            }
        )
        if r == 6:
            for pref, suff, pulses in sample_candidates:
                chk = probe_characteristic_cone(channel_id, pref, suff)
                rival_verified_pairs.append(
                    {
                        "pulses": pulses,
                        "zero_even_slots": _has_zero_even_slots(pref),
                        "delta": chk["delta"],
                    }
                )

    rival_all_ok = (
        len(rival_verified_pairs) == 8
        and all(bool(item["zero_even_slots"]) and item["delta"] == 1 for item in rival_verified_pairs)
    )
    return {
        "target_channel": channel_id,
        "silent_single_pulses": silent_single_pulses,
        "extinguishing_pulse_pairs": extinguishing_pulse_pairs,
        "delayed_landmark_pulses": delayed_landmark_pulses,
        "scaling": scaling_rows,
        "rival_checked_r6_pairs": rival_verified_pairs,
        "rival_all_ok": rival_all_ok,
    }
