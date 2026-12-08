"""Pytest verification suite for ARR-2026-3B7MWNSJS18TYAA4 v2 (zero-float exact)."""
from __future__ import annotations

import pathlib
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))

import ast_zero_float_audit
import exact_verify


def test_zero_float_ast_audit() -> None:
    assert ast_zero_float_audit.main() == 0


def test_suite_1_lie_algebra_and_flows() -> None:
    res = exact_verify.verify_suite_1()
    assert res["quaternion_homomorphism"] is True
    assert res["pauli_casimir"] == "-3/4"
    assert res["killing_diagonal"] == "-2"
    assert res["trig_curves_certified"] == 3
    assert res["distinct_edge_commutators_zero"] == 9


def test_suite_2_general_suN_fierz_and_su2_closures() -> None:
    res = exact_verify.verify_suite_2()
    assert len(res["suN_fierz_verified"]) == 4
    assert res["suN_fierz_verified"][0]["c_split"] == "-1"
    assert res["suN_fierz_verified"][0]["c_contact"] == "1/4"
    assert res["su2_closures"]["W_dir"] == ["-1/4", "-1/2"]
    assert res["su2_closures"]["W_rev"] == ["0", "3/4"]
    assert res["su2_closures"]["W_opp"] == ["1/4", "1/2"]
    assert res["su2_closures"]["W_split"] == ["-1/8", "1/8"]


def test_suite_3_singlet_triplet_and_iterated_ward() -> None:
    res = exact_verify.verify_suite_3()
    assert res["minimal_polynomial_zero"] is True
    assert res["singlet_eigenvalues"] == {"M12": "3/4", "Delta_diag": "0"}
    assert res["triplet_eigenvalues"] == {"M12": "-1/4", "Delta_diag": "-2"}
    assert len(res["iterated_powers"]) == 9
    assert res["iterated_powers"][1]["coeff_W_dir"] == "-1/4"
    assert res["iterated_powers"][1]["coeff_W_rev"] == "-1/2"
    assert res["iterated_powers"][2]["coeff_W_dir"] == "1/16"
    assert res["iterated_powers"][2]["coeff_W_rev"] == "-1/4"
    assert res["exp_flow_verified"] is True


def test_suite_4_weyl_orthogonality_and_haar_ibp() -> None:
    res = exact_verify.verify_suite_4()
    assert res["weyl_orthogonality_max_n"] == 4
    assert res["casimir_spectrum"][1]["c_n"] == "3/4"
    assert res["casimir_spectrum"][2]["c_n"] == "2"
    assert res["explicit_haar_ibp_odd_density"]["lhs"] == res["explicit_haar_ibp_odd_density"]["rhs"]
    assert res["explicit_haar_ibp_even_density"]["lhs"] == res["explicit_haar_ibp_even_density"]["rhs"]
    assert res["explicit_haar_ibp_even_density"]["lhs"] != "0"


def test_suite_5_nested_figure8_and_non_pointwise_obstruction() -> None:
    res = exact_verify.verify_suite_5()
    assert res["nested_figure8_ward_verified"] is True
    assert res["kappa_program_time"] == 2
    assert res["kappa_dhk_time"] == 1
    assert len(res["obstruction_at_identity"]) == 3
    assert res["rational_non_identity_witness"]["pointwise_residual"] != "0"
