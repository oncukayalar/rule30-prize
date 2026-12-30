"""End-to-end CLI running Firewall 1, blind discovery, Rival CEGAR, Rosetta, and Lean 4."""

from __future__ import annotations

import argparse
import json
import os
from pathlib import Path
import sys

from rule30_umwelt.bridge import assert_zero_rule30_math_leakage
from rule30_umwelt.learner import (
    analyze_channel_profiles,
    discover_sparse_pulse_scaling,
    run_seam_cover_cegar,
    run_valve_clearing_cegar,
    synthesize_valve_grammar,
)
from rule30_umwelt.narrator import interpret_discovery_report
from rule30_umwelt.verify import export_lean_certificate, verify_lean_certificate


def run_pipeline(
    artifacts_dir: Path | None = None,
    kit_lean_dir: Path | None = None,
    watchdog_script: Path | None = None,
    verify_lean: bool = False,
) -> dict[str, object]:
    pkg_root = Path(__file__).resolve().parent
    if artifacts_dir is None:
        artifacts_dir = pkg_root / "artifacts"
    artifacts_dir.mkdir(parents=True, exist_ok=True)

    # 1. Firewall 1 zero-leakage gate
    fw_guard = assert_zero_rule30_math_leakage(pkg_root / "learner")

    # 2. Blind variable-rank GF(2) Hankel & counterfactual twin separation
    hankel = analyze_channel_profiles(depths=(1, 2, 3, 4), seam_horizons=(1, 2, 3, 4, 5))

    # 3. Co-Resident Rival CEGAR Loop 1 (Hopcroft-minimized seam cover through W=6)
    seam_cegar = run_seam_cover_cegar(
        widths=(2, 3, 4, 5, 6), check_horizon=5, export_width=6
    )

    # 4. Co-Resident Rival CEGAR Loop 2 (collision hunt + saturated M=128 clearing family)
    valve_cegar = run_valve_clearing_cegar(prefix_half_len=7, max_suffix_half_len=12)

    # 5. Emergent free-slot branching grammar + sparse 2-pulse super-linear scaling
    grammar = synthesize_valve_grammar(prefix_half_len=5, max_suffix_half_len=9)
    pulse_scaling = discover_sparse_pulse_scaling(radii=(4, 6, 8, 10, 12, 14, 16))

    report: dict[str, object] = {
        "firewall_guard": fw_guard,
        "hankel_analysis": hankel,
        "seam_cover_cegar": seam_cegar,
        "valve_clearing_cegar": valve_cegar,
        "token_grammar": grammar.to_dict(),
        "sparse_pulse_scaling": pulse_scaling,
    }

    # 6. Post-hoc Rosetta audit (strictly outside learner/)
    report["rosetta_audit"] = interpret_discovery_report(report)

    # 7. Firewall 2 Lean 4.35.0 export & optional live compile check
    lean_out = artifacts_dir / "Rule30UmweltCertified.lean"
    export_lean_certificate(report, lean_out)
    report["lean_artifact"] = str(lean_out.name)
    if verify_lean and kit_lean_dir is not None:
        report["lean_verification"] = verify_lean_certificate(
            lean_out, kit_lean_dir, watchdog_script
        )

    out_json = artifacts_dir / "umwelt_discovery_report.json"
    out_json.write_text(json.dumps(report, indent=2), encoding="utf-8")
    return report


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="Run the rule30_umwelt blind discovery pipeline.")
    parser.add_argument("--verify-lean", action="store_true", help="Compile exported Lean 4 proof.")
    parser.add_argument(
        "--kit-lean-dir",
        type=Path,
        default=Path(os.environ["RULE30_KIT_LEAN_DIR"]) if "RULE30_KIT_LEAN_DIR" in os.environ else None,
        help="Path to a prebuilt Rule30PrizeKit lean/ directory.",
    )
    parser.add_argument(
        "--watchdog",
        type=Path,
        default=Path(os.environ["RULE30_WATCHDOG"]) if "RULE30_WATCHDOG" in os.environ else None,
        help="Optional RSS watchdog wrapper script.",
    )
    args = parser.parse_args(argv if argv is not None else sys.argv[1:])
    if args.verify_lean and args.kit_lean_dir is None:
        parser.error("--verify-lean requires --kit-lean-dir or RULE30_KIT_LEAN_DIR")

    report = run_pipeline(
        kit_lean_dir=args.kit_lean_dir,
        watchdog_script=args.watchdog if (args.watchdog and args.watchdog.exists()) else None,
        verify_lean=args.verify_lean,
    )
    print(
        json.dumps(
            {
                "firewall": report["firewall_guard"],
                "alpha_ranks": report["hankel_analysis"]["profiles"]["ch_alpha"]["gf2_ranks"],
                "beta_ranks": report["hankel_analysis"]["profiles"]["ch_beta"]["gf2_ranks"],
                "alpha_recurrence": report["hankel_analysis"]["profiles"]["ch_alpha"]["rank_recurrence"],
                "all_twins_separated": report["hankel_analysis"]["all_twins_separated"],
                "seam_final_width": report["seam_cover_cegar"]["final_width"],
                "seam_final_base": report["seam_cover_cegar"]["final_growth_base"],
                "seam_final_states": report["seam_cover_cegar"]["final_state_count"],
                "seam_union_closed": report["seam_cover_cegar"]["export_automaton"]["union_closed"],
                "valve_collision_found": report["valve_clearing_cegar"]["absorption_collision_found"],
                "valve_cleared": f"{report['valve_clearing_cegar']['cleared_count']}/{report['valve_clearing_cegar']['target_count']}",
                "valve_horizon": report["valve_clearing_cegar"]["horizon_half_len"],
                "pulse_r16_count": report["sparse_pulse_scaling"]["scaling"][-1]["le2_pulse_count"],
                "pulse_r16_gain": report["sparse_pulse_scaling"]["scaling"][-1]["gain_over_linear"],
                "pulse_extinguishing_pairs": report["sparse_pulse_scaling"]["extinguishing_pulse_pairs"],
                "rosetta_hankel_match": report["rosetta_audit"]["hankel_match"]["exact_match"],
                "lean_ok": report.get("lean_verification", {}).get("ok"),
                "lean_peak_rss_kb": report.get("lean_verification", {}).get("peak_rss_kb"),
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
