"""
Comprehensive & adversarial pytest suite for Paper 101:
  "Minimax Constant Collapse, Centered Diagonal Sandwiches, and Sharp Binary
   Lind-Singmaster Counting for Repeated Entries in Pascal's Triangle"
Author: Lluis Eriksson (MIT License)
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction
from pathlib import Path
import pytest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT.joinpath("verification")))
import verify_paper101 as v101  # noqa: E402


# =============================================================================
# 1. Zero-Float Primitives & Exact Arithmetic Tests
# =============================================================================

def test_ast_zero_float_clean() -> None:
    v101.audit_source_zero_float(ROOT.joinpath("verification", "verify_paper101.py"))


def test_nth_root_int_floor_exact() -> None:
    assert v101.nth_root_int_floor(0, 2) == 0
    assert v101.nth_root_int_floor(1, 5) == 1
    assert v101.nth_root_int_floor(15, 4) == 1
    assert v101.nth_root_int_floor(16, 4) == 2
    assert v101.nth_root_int_floor(80, 4) == 2
    assert v101.nth_root_int_floor(81, 4) == 3
    assert v101.nth_root_int_floor(1000000, 3) == 100


def test_ln5_and_minimax_constant_bracket() -> None:
    lo5, hi5 = v101.ln_gt1_bracket(Fraction(5, 1), 16)
    assert Fraction(1609437912, 1000000000) < lo5 < hi5 < Fraction(1609437913, 1000000000)
    clo, _ = v101.nth_root_frac_bracket(lo5, 4, 10)
    _, chi = v101.nth_root_frac_bracket(hi5, 4, 10)
    assert Fraction(11263375, 10000000) < clo < chi < Fraction(11263376, 10000000)


def test_pi_bracket_accuracy() -> None:
    plo, phi = v101.pi_bracket(14)
    assert Fraction(3141592653, 1000000000) < plo < phi < Fraction(3141592654, 1000000000)


def test_exp_pos_bracket_accuracy() -> None:
    elo, ehi = v101.exp_pos_bracket(Fraction(1, 1), 20)
    assert Fraction(2718281828, 1000000000) < elo < ehi < Fraction(2718281829, 1000000000)


def test_ln_pos_bracket_below_one() -> None:
    lo, hi = v101.ln_pos_bracket(Fraction(1, 2), 14)
    assert Fraction(-6931472, 10000000) < lo < hi < Fraction(-6931471, 10000000)
    assert v101.ln_pos_bracket(Fraction(1, 1), 10) == (Fraction(0, 1), Fraction(0, 1))


def test_comb_and_fall_fact_exact() -> None:
    assert v101.comb_exact(16, 2) == 120 == v101.comb_exact(10, 3)
    assert v101.comb_exact(21, 2) == 210 == v101.comb_exact(10, 4)
    assert v101.comb_exact(78, 2) == 3003 == v101.comb_exact(15, 5) == v101.comb_exact(14, 6)
    assert v101.fall_fact_exact(15, 5) == 3003 * 120


# =============================================================================
# 2. Core Theorem Certifier Tests
# =============================================================================

@pytest.mark.parametrize("ell,d_cut", [(400, 4), (915, 4), (915, 5), (1995, 6), (10475, 9), (81400, 15)])
def test_remond_cutoff_steps_pass(ell: int, d_cut: int) -> None:
    res = v101.certify_remond_cutoff_step(Fraction(ell, 1), d_cut, Fraction(113, 100))
    assert res["D"] == d_cut


@pytest.mark.parametrize("c_num,c_den", [(1, 1), (11, 10), (9, 8), (1126, 1000), (112633, 100000)])
def test_minimax_infeasibility_below_limit(c_num: int, c_den: int) -> None:
    res = v101.certify_minimax_infeasibility(Fraction(c_num, c_den))
    assert res["c_cand"] == str(Fraction(c_num, c_den))


@pytest.mark.parametrize("k,x", [(2, 1000), (3, 10000), (4, 100000), (5, 1000000), (6, 100000000)])
def test_centered_diagonal_count_exact(k: int, x: int) -> None:
    res = v101.certify_centered_diagonal_count(k, x)
    assert res["lower_bound"] <= res["exact_count"] <= res["upper_bound"]
    assert res["width"] <= 1


def test_bombieri_pila_pairs_valid() -> None:
    assert v101.certify_bombieri_pila_pair(2, 6, 2)["product"] == 12
    assert v101.certify_bombieri_pila_pair(3, 5, 2)["product"] == 15
    assert v101.certify_bombieri_pila_pair(3, 5, 3)["product"] == 15
    assert v101.certify_bombieri_pila_pair(4, 5, 4)["product"] == 20


@pytest.fixture(scope="module")
def fresh_run(tmp_path_factory: pytest.TempPathFactory) -> tuple[Path, dict]:
    tdir = tmp_path_factory.mktemp("p101_certs")
    res = v101.verify_all(tdir)
    return (tdir, res)


def test_full_verification_16_certs(fresh_run: tuple[Path, dict]) -> None:
    tdir, res = fresh_run
    assert res["count"] == 16
    assert res["protocol"] == "PASCAL-SHARP-DENSITY-1.0"
    manifest = json.loads(tdir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert manifest["count"] == 16
    assert len(manifest["manifest_sha256"]) == 64


def test_on_disk_certificates_match_fresh_generation(fresh_run: tuple[Path, dict]) -> None:
    tdir, fresh = fresh_run
    disk_dir = ROOT.joinpath("certificates")
    disk_manifest = json.loads(disk_dir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    fresh_manifest = json.loads(tdir.joinpath("MANIFEST.json").read_text(encoding="utf-8"))
    assert disk_manifest["manifest_sha256"] == fresh_manifest["manifest_sha256"]
    assert disk_manifest["count"] == fresh["count"] == 16
    for rec in fresh["certificates"]:
        cid = rec["certificate_id"]
        disk_rec = json.loads(disk_dir.joinpath(f"{cid}.json").read_text(encoding="utf-8"))
        assert disk_rec == rec
        saved_hash = disk_rec.pop("sha256")
        assert v101.sha256_json(disk_rec) == saved_hash


# =============================================================================
# 3. 30 Adversarial Forgery & Mutation Resistance Tests
# =============================================================================

def test_forgery_01_remond_cutoff_too_large_at_ell_400() -> None:
    with pytest.raises(AssertionError, match="Remond collision budget exceeded"):
        v101.certify_remond_cutoff_step(Fraction(400, 1), 5, Fraction(113, 100))


def test_forgery_02_remond_cutoff_too_small_at_ell_1100() -> None:
    with pytest.raises(AssertionError, match="Tail coefficient failed"):
        v101.certify_remond_cutoff_step(Fraction(1100, 1), 4, Fraction(113, 100))


def test_forgery_03_remond_cutoff_subminimax_target_fails() -> None:
    with pytest.raises(AssertionError, match="Tail coefficient failed"):
        v101.certify_remond_cutoff_step(Fraction(81400, 1), 14, Fraction(11, 10))


def test_forgery_04_remond_rejects_small_ell() -> None:
    with pytest.raises(AssertionError, match="ell must be >= 400"):
        v101.certify_remond_cutoff_step(Fraction(399, 1), 4, Fraction(113, 100))


def test_forgery_05_remond_rejects_d_below_4() -> None:
    with pytest.raises(AssertionError, match="d_cut must be >= 4"):
        v101.certify_remond_cutoff_step(Fraction(400, 1), 3, Fraction(113, 100))


def test_forgery_06_remond_rejects_bool_d() -> None:
    with pytest.raises(AssertionError):
        v101.certify_remond_cutoff_step(Fraction(400, 1), True, Fraction(113, 100))  # type: ignore[arg-type]


def test_forgery_07_minimax_infeasibility_rejects_valid_113_over_100() -> None:
    with pytest.raises(AssertionError, match="NOT strictly below"):
        v101.certify_minimax_infeasibility(Fraction(113, 100))


def test_forgery_08_minimax_infeasibility_rejects_11264_over_10000() -> None:
    with pytest.raises(AssertionError, match="NOT strictly below"):
        v101.certify_minimax_infeasibility(Fraction(11264, 10000))


def test_forgery_09_minimax_infeasibility_rejects_leshem_sayag_2() -> None:
    with pytest.raises(AssertionError, match="NOT strictly below"):
        v101.certify_minimax_infeasibility(Fraction(2, 1))


def test_forgery_10_minimax_rejects_nonpositive() -> None:
    with pytest.raises(AssertionError):
        v101.certify_minimax_infeasibility(Fraction(0, 1))


def test_forgery_11_bombieri_pila_rejects_solved_2_3() -> None:
    with pytest.raises(AssertionError, match="exclusion set"):
        v101.certify_bombieri_pila_pair(2, 3, 2)


def test_forgery_12_bombieri_pila_rejects_solved_2_4() -> None:
    with pytest.raises(AssertionError, match="exclusion set"):
        v101.certify_bombieri_pila_pair(2, 4, 2)


def test_forgery_13_bombieri_pila_rejects_solved_3_4() -> None:
    with pytest.raises(AssertionError, match="exclusion set"):
        v101.certify_bombieri_pila_pair(3, 4, 3)


def test_forgery_14_bombieri_pila_rejects_solved_2_5() -> None:
    with pytest.raises(AssertionError, match="exclusion set"):
        v101.certify_bombieri_pila_pair(2, 5, 2)


def test_forgery_15_bombieri_pila_rejects_nonordered() -> None:
    with pytest.raises(AssertionError):
        v101.certify_bombieri_pila_pair(5, 5, 2)


def test_forgery_16_centered_diag_rejects_x_below_central_binom() -> None:
    with pytest.raises(AssertionError):
        v101.certify_centered_diagonal_count(4, 69)  # C(8,4)=70


def test_forgery_17_centered_diag_rejects_k_eq_1() -> None:
    with pytest.raises(AssertionError):
        v101.certify_centered_diagonal_count(1, 100)


def test_forgery_18_centered_upper_strict_at_n_eq_2k() -> None:
    for k in range(2, 15):
        n = 2 * k
        ff = Fraction(v101.fall_fact_exact(n, k), 1)
        m = Fraction(2 * n - (k - 1), 2)
        assert ff < v101.frac_pow_int(m, k)


def test_forgery_19_lind_singmaster_cassini_fails_if_index_perturbed() -> None:
    fibs = [0, 1]
    for _ in range(20):
        fibs.append(fibs[-1] + fibs[-2])
    ni = fibs[4] * fibs[5]
    ki = fibs[2] * fibs[5]
    mi = ni - ki
    assert ni * (ki + 1) == mi * (mi - 1)
    assert (ni + 1) * (ki + 1) != mi * (mi - 1)


def test_forgery_20_ln_rejects_x_le_1() -> None:
    with pytest.raises(AssertionError):
        v101.ln_gt1_bracket(Fraction(1, 1))


def test_forgery_21_frac_div_rejects_zero() -> None:
    with pytest.raises(AssertionError):
        v101.frac_div(Fraction(1, 1), Fraction(0, 1))


def test_forgery_22_ast_catches_float_literal(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = 1.126\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned float/complex literal"):
        v101.audit_source_zero_float(p)


def test_forgery_23_ast_catches_math_import(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("import math\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned float import"):
        v101.audit_source_zero_float(p)


def test_forgery_24_ast_catches_div_operator(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = 5 / 2\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned operator Div"):
        v101.audit_source_zero_float(p)


def test_forgery_25_ast_catches_pow_operator(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("x = 5 ** 4\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned operator Pow"):
        v101.audit_source_zero_float(p)


def test_forgery_26_ast_catches_string_fraction(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("from fractions import Fraction\nx = Fraction('1.13')\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned string Fraction"):
        v101.audit_source_zero_float(p)


def test_forgery_27_ast_catches_from_float(tmp_path: Path) -> None:
    p = tmp_path.joinpath("bad.py")
    p.write_text("from fractions import Fraction\nx = Fraction.from_float(1)\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="from_float"):
        v101.audit_source_zero_float(p)


def test_forgery_28_ast_catches_builtins_and_getattr(tmp_path: Path) -> None:
    p1 = tmp_path.joinpath("bad1.py")
    p1.write_text("import builtins\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned float import"):
        v101.audit_source_zero_float(p1)
    p2 = tmp_path.joinpath("bad2.py")
    p2.write_text("x = getattr(int, 'real')\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned call getattr"):
        v101.audit_source_zero_float(p2)


def test_forgery_29_ast_catches_eval_and_aug_div(tmp_path: Path) -> None:
    p1 = tmp_path.joinpath("bad1.py")
    p1.write_text("x = eval('5')\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned call eval"):
        v101.audit_source_zero_float(p1)
    p2 = tmp_path.joinpath("bad2.py")
    p2.write_text("x = 6\nx /= 2\n", encoding="utf-8")
    with pytest.raises(AssertionError, match="Banned augmented operator"):
        v101.audit_source_zero_float(p2)


def test_forgery_30_sha256_tamper_detection(fresh_run: tuple[Path, dict]) -> None:
    tdir, _ = fresh_run
    p = tdir.joinpath("C02.json")
    rec = json.loads(p.read_text(encoding="utf-8"))
    rec["data"]["count"] += 1
    saved = rec.pop("sha256")
    assert v101.sha256_json(rec) != saved
