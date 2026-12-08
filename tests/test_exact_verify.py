"""Pytest suite for ARR-2025-1D8QJ84MY09CNBJ8 (v2).
Enforces AST zero-float hygiene and verifies all 6 exact rational/SymPy suites.
"""
from __future__ import annotations
import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_ast_zero_float_audit() -> None:
    violations = ast_zero_float_audit.run_audit(ROOT)
    assert violations == [], f"Zero-float violations: {violations}"


def test_suite1_strict_secular_and_coarse_graining() -> None:
    res = exact_verify.suite1_strict_secular_and_coarse_graining()
    assert res["strict_2level_gibbs_exact"] is True
    assert res["strict_2level_commutator_identity"] is True
    assert res["strict_2level_diag_offdiag_additive"] is True
    assert res["coarse_3level_ladder_gibbs_entry22"] == 7
    assert res["coarse_3level_kms_asym_pair"] == [36, 4]
    assert res["coarse_3level_fork_pinching_entry12"] == 4
    assert res["coarse_3level_fork_gibbs_coherence12"] == 71


def test_suite2_variational_and_deflation_witnesses() -> None:
    res = exact_verify.suite2_variational_and_deflation_witnesses()
    assert res["subspace_kernel_drop"] == ["1", "1/2"]
    assert res["identity_overlap_deflation"] == ["1/10", "1"]


def test_suite3_exact_rational_2site_pythagorean_tfim() -> None:
    res = exact_verify.suite3_exact_rational_2site_pythagorean_tfim()
    assert res["eigenvalues"] == [-5, -3, 3, 5]
    assert res["S1z_w0_deloc_w_gt1_sq"] == "17/25"
    assert res["S1z_bohr_freqs"] == [-10, -6, 0, 6, 10]
    assert res["S1x_bohr_freqs"] == [-8, -2, 2, 8]
    assert res["exact_channels"]["Sz"]["rate_z2_Kcent"] == "54992521/73469952"
    assert res["exact_channels"]["Sz"]["rate_x2_Kcent"] == "197423/569600"
    assert res["odd_parity_Q2_eigenvalue"] == "257/2560"
    assert res["bare_eta2_is_not_eigenoperator"] is True


def test_suite4_bogoliubov_sum_rules() -> None:
    res = exact_verify.suite4_bogoliubov_sum_rules()
    assert res["N4_sum_Gamma"] == "9/4"
    assert res["N4_min_gap_Sx"] == "3/16"
    assert res["N4_l1_alpha_Sz"] == "7/5"
    assert res["standing_wave_norm_identity"] is True


def test_suite5_bkm_kms_frechet_and_prop84_refutation() -> None:
    res = exact_verify.suite5_bkm_kms_frechet_and_prop84_refutation()
    assert res["frechet_C_u2_matches_BKM"] is True
    assert res["phi_beta_nu_exact_identity"] is True
    assert res["single_sector_cancellation"] is True
    assert res["prop84_refutation"] == ["9/4", "1/2"]
    assert res["multisector_sandwich"] == ["5/2", "6", "10"]


def test_suite6_resource_horizon_and_dilution() -> None:
    res = exact_verify.suite6_resource_horizon_and_dilution()
    assert res["linearized_power_ratio"] == "1"
    assert res["mlsi_power_floor"] == "1/10"
    assert res["dilution_recession_N33"] == ["8/165", "1/20"]


def test_all_suites_run_cleanly() -> None:
    res = exact_verify.run_all()
    assert len(res) == 6
