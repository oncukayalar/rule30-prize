"""Unit test suite for Firewall 1, blind variable-rank discovery, Rival CEGAR, and Lean 4 export."""

from __future__ import annotations

import os
from pathlib import Path
import tempfile
import unittest

from rule30_umwelt.bridge import assert_zero_rule30_math_leakage
from rule30_umwelt.bridge.causal_chamber import (
    _cone_top,
    _mirror_delta_alpha_int,
    _mirror_delta_beta_int,
    _step_rule_alpha,
    _step_rule_beta,
    probe_slot_drive,
    probe_valve_rows,
)
from rule30_umwelt.learner import (
    analyze_channel_profiles,
    discover_sparse_pulse_scaling,
    run_seam_cover_cegar,
    run_valve_clearing_cegar,
)
from rule30_umwelt.verify import export_lean_certificate, verify_lean_certificate


class TestRule30Umwelt(unittest.TestCase):
    def test_firewall_guard_passes_and_catches_leak(self) -> None:
        res = assert_zero_rule30_math_leakage()
        self.assertEqual(res["status"], "PASS")
        self.assertEqual(res["violations"], 0)

        with tempfile.TemporaryDirectory() as tmp:
            bad = Path(tmp) / "leaky.py"
            bad.write_text("# mention Walsh transform\nx = 1\n", encoding="utf-8")
            with self.assertRaisesRegex(AssertionError, "leakage"):
                assert_zero_rule30_math_leakage(Path(tmp))

    def test_alpha_fast_probe_matches_bruteforce(self) -> None:
        for half_len in (1, 2, 3, 4):
            vset = set(probe_valve_rows("ch_alpha", half_len))
            bf = set()
            for m in range(1 << (2 * half_len)):
                row = tuple((m >> (2 * half_len - 1 - i)) & 1 for i in range(2 * half_len))
                d_bf = _cone_top(_step_rule_alpha, row + (0,)) ^ _cone_top(
                    _step_rule_alpha, row + (1,)
                )
                self.assertEqual(d_bf, _mirror_delta_alpha_int(m, 2 * half_len, 0, 0))
                if d_bf == 1:
                    bf.add(row)
            self.assertEqual(vset, bf)
            self.assertEqual(len(bf), 1 << half_len)

    def test_beta_fast_probe_matches_bruteforce(self) -> None:
        for half_len in (1, 2, 3):
            vset = set(probe_valve_rows("ch_beta", half_len))
            bf = set()
            for m in range(1 << (2 * half_len)):
                row = tuple((m >> (2 * half_len - 1 - i)) & 1 for i in range(2 * half_len))
                d_bf = _cone_top(_step_rule_beta, row + (0,)) ^ _cone_top(
                    _step_rule_beta, row + (1,)
                )
                self.assertEqual(d_bf, _mirror_delta_beta_int(m, 2 * half_len, 0, 0))
                if d_bf == 1:
                    bf.add(row)
            self.assertEqual(vset, bf)

    def test_blind_hankel_variable_rank_and_twin_separation(self) -> None:
        res = analyze_channel_profiles(depths=(1, 2, 3, 4), seam_horizons=(1, 2, 3, 4, 5))
        self.assertTrue(res["all_twins_separated"])
        alpha = res["profiles"]["ch_alpha"]
        self.assertEqual(alpha["gf2_ranks"], [2, 6, 22, 86])
        self.assertTrue(alpha["rank_recurrence"]["detected"])
        self.assertEqual(alpha["rank_recurrence"]["a"], 4)
        self.assertEqual(alpha["rank_recurrence"]["b"], -2)
        self.assertEqual(res["profiles"]["ch_beta"]["gf2_ranks"], [1, 1, 1, 1])
        self.assertEqual(res["profiles"]["ch_gamma"]["gf2_ranks"], [1, 1, 1, 1])

    def test_slot_drive_matches_bruteforce(self) -> None:
        for ch, fn in (("ch_alpha", _step_rule_alpha), ("ch_beta", _step_rule_beta)):
            for r in (1, 2, 3):
                for d in (0, 1, 2, 3):
                    for mask in range(1 << d):
                        drive = tuple((mask >> i) & 1 for i in range(d))
                        res = probe_slot_drive(ch, r, drive)
                        self.assertEqual(res["delta"], 1)
                        pref = tuple(res["prefix"])  # type: ignore[arg-type]
                        suff = tuple(res["suffix"])  # type: ignore[arg-type]
                        self.assertEqual(len(pref), 2 * r)
                        self.assertEqual(len(suff), 2 * d)
                        for k in range(r):
                            self.assertEqual(pref[2 * k], 0)
                        row = pref + suff
                        d_bf = _cone_top(fn, row + (0,)) ^ _cone_top(fn, row + (1,))
                        self.assertEqual(d_bf, 1)

    def test_quotient_minimization_and_multitick_tokens(self) -> None:
        seam = run_seam_cover_cegar(widths=(2, 3, 4, 5, 6), check_horizon=5, export_width=6)
        self.assertTrue(seam["converged"])
        self.assertTrue(seam["strictly_below_trivial_4"])
        self.assertTrue(seam["export_automaton"]["union_closed"])
        raw_counts = [r["raw_state_count"] for r in seam["rounds"][1:]]
        min_counts = [r["state_count"] for r in seam["rounds"][1:]]
        self.assertEqual(raw_counts, [3, 9, 21, 63, 279])
        self.assertEqual(min_counts, [3, 8, 14, 42, 185])
        self.assertTrue(all(r["union_closed"] for r in seam["rounds"][1:]))
        self.assertLess(seam["final_growth_base"], 2.35)
        self.assertIn("3", seam["multitick_tokens"]["by_block_length"])

    def test_sparse_pulse_scaling_and_extinguishing_pairs(self) -> None:
        pulse = discover_sparse_pulse_scaling(radii=(4, 6, 8, 10))
        self.assertTrue(pulse["rival_all_ok"])
        self.assertIn([1, 3], pulse["extinguishing_pulse_pairs"])
        self.assertIn([2, 3], pulse["extinguishing_pulse_pairs"])
        self.assertIn(0, pulse["silent_single_pulses"])
        self.assertIn(3, pulse["silent_single_pulses"])
        row_r10 = pulse["scaling"][-1]
        self.assertEqual(row_r10["prefix_half_len"], 10)
        self.assertGreater(row_r10["le2_pulse_count"], 5 * row_r10["linear_baseline"])

    def test_rival_cegar_loops_converge(self) -> None:
        seam = run_seam_cover_cegar(widths=(2, 3, 4), check_horizon=5)
        self.assertTrue(seam["converged"])
        self.assertTrue(seam["strictly_below_trivial_4"])
        self.assertLess(seam["final_growth_base"], 2.5)

        valve = run_valve_clearing_cegar(prefix_half_len=6, max_suffix_half_len=10)
        self.assertTrue(valve["absorption_collision_found"])
        self.assertTrue(valve["saturated"])
        self.assertEqual(valve["cleared_count"], 64)
        self.assertEqual(valve["horizon_half_len"], 16)

    def test_lean_export_has_zero_sorry_and_optional_compile(self) -> None:
        report = {
            "hankel_analysis": analyze_channel_profiles(
                depths=(1, 2, 3, 4), seam_horizons=(1, 2, 3, 4, 5)
            ),
            "seam_cover_cegar": run_seam_cover_cegar(
                widths=(2, 3, 4, 5, 6), check_horizon=5, export_width=6
            ),
            "valve_clearing_cegar": run_valve_clearing_cegar(
                prefix_half_len=6, max_suffix_half_len=10
            ),
        }
        with tempfile.TemporaryDirectory() as tmp:
            lean_file = export_lean_certificate(report, Path(tmp) / "Rule30UmweltCertified.lean")
            src = lean_file.read_text(encoding="utf-8")
            self.assertNotIn("sorry", src)
            self.assertNotIn("native_decide", src)
            self.assertIn("even_zero_cleared_bounds", src)
            self.assertIn("umwelt_twoColCount_mul_le", src)
            self.assertIn("umwelt_twoColCount_lt_hedlund", src)

            kit_dir = os.environ.get("RULE30_KIT_LEAN_DIR")
            if kit_dir:
                wd = os.environ.get("RULE30_WATCHDOG")
                ver = verify_lean_certificate(
                    lean_file, Path(kit_dir), Path(wd) if wd else None
                )
                self.assertTrue(ver["ok"], msg=str(ver))
                self.assertFalse(ver["has_sorryAx"])
                self.assertFalse(ver["has_native_decide"])


if __name__ == "__main__":
    unittest.main()
