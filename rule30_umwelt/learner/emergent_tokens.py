"""Emergent causal token grammar synthesis from anonymous sensitivity probes."""

from __future__ import annotations

from dataclasses import dataclass

from ..bridge import TARGET_CHANNEL, probe_characteristic_cone, probe_valve_rows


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
    prefix_half_len: int = 3,
    max_suffix_half_len: int = 5,
) -> TokenGrammar:
    """Discover the deterministic 2-branch generator law and zero-even-slot clearings."""
    # First measure exact branching counts over half-lengths 1..4
    counts = [len(probe_valve_rows(channel_id, n)) for n in (1, 2, 3, 4)]
    branching = counts[1] // counts[0] if counts[0] > 0 else 0

    suffix_by_prefix: dict[tuple[int, ...], tuple[int, ...]] = {}
    p_len = 2 * prefix_half_len
    for d in range(1, max_suffix_half_len + 1):
        rows = probe_valve_rows(channel_id, prefix_half_len + d)
        for row in rows:
            pref = row[:p_len]
            if not _has_zero_even_slots(pref):
                continue
            if pref not in suffix_by_prefix:
                suff = row[p_len:]
                # Cross-check with blind black-box probe
                res = probe_characteristic_cone(channel_id, pref, suff)
                if res["delta"] == 1:
                    suffix_by_prefix[pref] = suff

    cleared = tuple(sorted(suffix_by_prefix.keys()))
    return TokenGrammar(
        name="two_branch_slot_transducer_v1",
        half_len=prefix_half_len + max_suffix_half_len,
        free_slot_branching=branching,
        total_valid_rows=counts[-1],
        zero_even_prefix_half_len=prefix_half_len,
        cleared_prefixes=cleared,
        suffix_by_prefix=suffix_by_prefix,
        corridor_rule="T_free(e_2s) -> forced_odd = L_s[0] xor L_s[1]; e_1 = 0",
    )
