"""Post-hoc Rosetta interpreter mapping blind discoveries to kit theorems.

Strictly isolated from rule30_umwelt/learner/ (Firewall 1).
"""

from __future__ import annotations


def interpret_discovery_report(report: dict[str, object]) -> dict[str, object]:
    """Attach human Rule 30 literature/kit correspondences after blind discovery."""
    profiles = report["hankel_analysis"]["profiles"]  # type: ignore[index]
    alpha_ranks = profiles["ch_alpha"]["gf2_ranks"]
    expected_cap = [(4**r + 2) // 3 for r in profiles["ch_alpha"]["depths"]]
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
            "kit_theorem": "Rule30TwoColumnEntropy / Rule30TwoColumnEntropyEight",
            "final_growth_base": report["seam_cover_cegar"]["final_growth_base"],  # type: ignore[index]
            "note": "Subset-cover automaton matches the eastern-strip cover architecture.",
        },
        "valve_cegar_match": {
            "collision_kit_theorem": "Rule30ApexObstructions.or_absorption_collision_family",
            "forcing_kit_theorem": "Rule30ApexObstructions.makeG0_iff_inG0",
            "bounds_kit_theorem": "Rule30ApexModels.even_zero_cleared_bounds",
            "note": "Blind 2-branch forcing law matches InG0 bijection (2^n rows at length 2n).",
        },
        "twin_divergence_match": {
            "ch_beta_theorem": "Rule30MaskedClasses / Rule30TwoColumnSpectrum (Rule 210 vs Rule 30)",
            "ch_gamma_theorem": "Rule30AffineFactors (linear XOR vs nonlinear OR-shielding)",
        },
    }
