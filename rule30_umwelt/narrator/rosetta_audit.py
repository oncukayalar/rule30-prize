"""Post-hoc Rosetta interpreter mapping blind discoveries to kit theorems.

Strictly isolated from rule30_umwelt/learner/ (Firewall 1).
"""

from __future__ import annotations


def interpret_discovery_report(report: dict[str, object]) -> dict[str, object]:
    """Attach human Rule 30 literature/kit correspondences after blind discovery."""
    profiles = report["hankel_analysis"]["profiles"]  # type: ignore[index]
    alpha_ranks = profiles["ch_alpha"]["gf2_ranks"]
    expected_cap = [(4**r + 2) // 3 for r in profiles["ch_alpha"]["depths"]]
    seam = report["seam_cover_cegar"]  # type: ignore[index]
    valve = report["valve_clearing_cegar"]  # type: ignore[index]
    pulse_info = report.get("sparse_pulse_scaling")
    pulse_summary: dict[str, object] = {}
    if isinstance(pulse_info, dict) and pulse_info.get("scaling"):
        top = pulse_info["scaling"][-1]  # type: ignore[index]
        pulse_summary = {
            "kit_theorem": "Rule30ApexModels.even_zero_cleared_bounds (super-linear candidate vs linear (N+1)/2)",
            "horizon_half_len": top["horizon_half_len"],
            "le2_pulse_count": top["le2_pulse_count"],
            "linear_baseline": top["linear_baseline"],
            "gain_over_linear": top["gain_over_linear"],
            "extinguishing_pulse_pairs": pulse_info.get("extinguishing_pulse_pairs", []),
        }
    return {
        "channel_identities": {
            "ch_alpha": "Rule 30 (l XOR (c OR r))",
            "ch_beta": "Rule 210 (l XOR (!c AND r))",
            "ch_gamma": "Rule 90 (l XOR r)",
            "ch_tau5": "Period-5 torus orbit (0,0,1,1,1)",
        },
        "hankel_match": {
            "discovered_ranks": alpha_ranks,
            "kit_theorem": "Rule30ApexObstructions.delta_f2_factor_cut_even",
            "formula": "(4^r + 2) / 3",
            "expected_ranks": expected_cap,
            "exact_match": alpha_ranks == expected_cap,
        },
        "seam_cegar_match": {
            "kit_theorem": "Rule30TwoColumnEntropy.twoColCount / Hedlund 4 * 3^m threshold",
            "final_width": seam.get("final_width"),  # type: ignore[union-attr]
            "final_state_count": seam.get("final_state_count"),  # type: ignore[union-attr]
            "final_growth_base": seam["final_growth_base"],  # type: ignore[index]
            "union_closed": seam.get("export_automaton", {}).get("union_closed"),  # type: ignore[union-attr]
            "note": "Hopcroft-minimized union-closed eastern-strip cover directly bounds realized Rule 30 two-column words and beats Hedlund's 4 * 3^m bound.",
        },
        "valve_cegar_match": {
            "collision_kit_theorem": "Rule30ApexObstructions.or_absorption_collision_family",
            "forcing_kit_theorem": "Rule30ApexObstructions.makeG0_iff_inG0",
            "bounds_kit_theorem": "Rule30ApexModels.even_zero_cleared_bounds (all 8 conjuncts / 7 machine models)",
            "cleared_count": valve.get("cleared_count"),  # type: ignore[union-attr]
            "horizon_half_len": valve.get("horizon_half_len"),  # type: ignore[union-attr]
            "note": "Blind 2-branch forcing law matches InG0 bijection (2^n rows at length 2n); saturated family exceeds the linear (N+1)/2 white-suffix cap across NFA, co-NFA, UFA, XorNFA, DFA, CommTree, and TwoWayDFA.",
        },
        "sparse_pulse_match": pulse_summary,
        "twin_divergence_match": {
            "ch_beta_theorem": "Rule30MaskedClasses / Rule30TwoColumnSpectrum (Rule 210 vs Rule 30)",
            "ch_gamma_theorem": "Rule30AffineFactors (linear XOR vs nonlinear OR-shielding)",
        },
    }
