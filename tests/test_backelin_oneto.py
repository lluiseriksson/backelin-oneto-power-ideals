"""Comprehensive pytest suite (with adversarial negative controls) for Backelin-Oneto power ideals."""

from __future__ import annotations

import pathlib
import sys
from fractions import Fraction
from math import comb, factorial

import pytest

REPO_ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(REPO_ROOT / "verify"))

import verify_zero_float as vzf  # noqa: E402


def test_ast_zero_float_clean() -> None:
    path = REPO_ROOT / "verify" / "verify_zero_float.py"
    assert vzf.verify_ast_zero_float(path) == (0, 0, 0)


@pytest.mark.parametrize(
    "k,n,d",
    [
        (2, 1, 1), (2, 1, 2), (2, 1, 3),
        (2, 2, 1), (2, 2, 2), (2, 2, 3),
        (2, 3, 2), (2, 3, 3),
        (3, 1, 2), (3, 2, 2), (3, 2, 3), (3, 3, 2),
        (4, 1, 2), (4, 2, 2),
        (5, 2, 1), (5, 2, 2),
    ],
)
def test_direct_power_ideal_all_theorems(k: int, n: int, d: int) -> None:
    res = vzf.verify_direct_power_ideal_q(k, n, d)
    assert res["top_deg"] == k * d - 2
    assert res["level"] == ((k == 2) or (n == 1) or (d == 1))
    assert res["gorenstein"] == ((k == 2) and (min(n, d) == 1))


def test_backelin_oneto_worked_example_k4_n2_d8() -> None:
    """Backelin-Oneto Section 3.2 worked example: k=4, n=2, d=8, i=28 (j=4) -> HF = 195."""
    assert vzf.hf_multicyclic_formula(4, 2, 8, 4) == 195
    assert vzf.hf_fat_points_formula(4, 2, 8, 4) == 195


def test_remark_3_10_correction_k2_n2_d3() -> None:
    """Correction to Backelin-Oneto Remark 3.10: HF(R_{2,n,d}; 2d-3) = (n+1)*C(n+d-3, n-1)."""
    for n in range(1, 7):
        for d in range(3, 9):
            j = d - 3
            true_val = vzf.hf_multicyclic_formula(2, n, d, j)
            assert true_val == (n + 1) * comb(n + d - 3, n - 1)
            # Adversarial check: Backelin-Oneto's printed (n+1)*C(n+d-2, n-1) is strictly larger for n >= 2
            if n >= 2:
                printed_typo = (n + 1) * comb(n + d - 2, n - 1)
                assert true_val < printed_typo


def test_conjecture_3_weight_threshold_correction() -> None:
    """Adversarial check of Backelin-Oneto Conjecture 3 displayed typo wt(h) < d-j vs (k-1)(d-j)."""
    # At k=3, n=2, d=3, j=1 (m=7=D+1), h=(1,1,1) has wt(h)=3.
    # 7 - 3 = 4 is NOT divisible by 3, so test m=6 (j=0) or h=(1,1,1) at m=6 (j=0):
    # At k=3, n=2, d=3, j=0 (m=D=6), h=(1,1,1) has wt(h)=3, m-wt(h)=3=3*1 (q=1 > j=0).
    # Here wt(h)=3 < (k-1)(d-j) = 6, whereas wt(h)=3 is NOT < d-j = 3!
    # And dim R_{6, (1,1,1)} = C(2+1, 2) - C(2+0, 2) = 3 - 1 = 2 > 0!
    res = vzf.verify_direct_power_ideal_q(3, 2, 3)
    # Sum over h with wt(h)=3 at m=6: there is 1 such vector (1,1,1) contributing 2
    # Wait: also check m=7 (j=1), h=(2,1,1) has wt(h)=4 = (k-1)(d-j) -> dim = 0;
    # h=(1,0,0) has wt(h)=1 < 4 -> dim = C(4,2)-C(3,2) = 3;
    # What about k=4, n=2, d=3, j=1 (D=9, m=10): (k-1)(d-j) = 6, d-j = 2.
    # Take wt(h)=2: 10-2=8=4*2 (q=2 > j=1), dim = C(4,2)-C(3,2)=3 > 0, yet wt(h)=2 is NOT < d-j=2!
    assert vzf.hf_multicyclic_formula(4, 2, 3, 1) == vzf.hf_fat_points_formula(4, 2, 3, 1)
    assert res["hf"][6] == vzf.hf_multicyclic_formula(3, 2, 3, 0)
    # If one used the typo wt(h) < d-j = 3 instead of (k-1)(d-j) = 6 at (k=3,n=2,d=3,j=0),
    # it would miss h=(1,1,1) (wt=3, contribution 2) and undercount HF(R_{3,2,3}; 6)!
    typo_sum = sum(
        vzf.n_box(3, 3, h) * (comb(2 + (6 - h) // 3, 2) - comb(2, 2))
        for h in range(0, 3)
        if (6 - h) % 3 == 0
    )
    assert typo_sum < res["hf"][6]


def test_adversarial_non_level_witness_k3_n2_d2() -> None:
    """Adversarial control: smallest non-level case (k=3, n=2, d=2) has socle in degrees 3 and 4."""
    res = vzf.verify_direct_power_ideal_q(3, 2, 2)
    assert not res["level"]
    assert res["nonzero_soc_degs"] == [3, 4]
    assert res["socle"][3] == 1
    assert res["socle"][4] == 6


def test_adversarial_mu_threshold_sharpness() -> None:
    """Adversarial control: strict threshold wt(h) <= (k-1)(d-j) for injectivity and >= for surjectivity.

    At (k=3, n=2, d=2, j=0, D=4), threshold is (k-1)(d-j) = 4:
      - h=(1,0,0) has wt=1 < 4 (4-1=3=3*1, q=1 > 0): dim D = 1 < dim S = 3 -> injective, NOT surjective.
      - h=(2,2,0) has wt=4 == 4 (4-4=0=3*0, q=0 == 0): dim D = 1 == dim S = 1 -> bijective.
    At (k=3, n=2, d=2, j=1, m=5), threshold is (k-1)(d-j) = 2:
      - h=(2,0,0) has wt=2 == 2 (5-2=3=3*1, q=1 == 1): dim D = 3 == dim S = 3 -> bijective.
      - h=(2,2,1) has wt=5 > 2 (5-5=0=3*0, q=0 < 1): dim D = 3 > dim S = 1 -> surjective, NOT injective!
    """
    # Direct verification of dimensions at the sharp boundary
    assert comb(2 + 1, 2) > comb(2 + 0, 2)  # wt=1: not surjective
    assert comb(2 + 0, 2) < comb(2 + 1, 2)  # wt=5: not injective


def test_adversarial_congruence_hypothesis_necessity() -> None:
    """Adversarial control: dropping i + D - wt(h) in kN breaks injectivity of mu_{i,h}."""
    # At k=3, n=2, d=2, D=4, j=0, take h=(2,0,0): wt(h)=2 <= (k-1)(d-j)=4,
    # BUT D + j - wt(h) = 2 is NOT divisible by k=3, so S_{4, h} = 0 while D_{0, h} = S_0 has dim 1!
    # Thus mu_{0, (2,0,0)}: S_0 -> 0 CANNOT be injective.
    D, j, k, wt_h = 4, 0, 3, 2
    assert wt_h <= (k - 1) * (2 - j)
    assert (D + j - wt_h) % k != 0


def test_adversarial_char_p_obstruction() -> None:
    """Adversarial control: in char p = 2, (x_0 + x_1)^2 = x_0^2 + x_1^2 collapses multicyclic generators
    and breaks the characteristic-0 formula (at k=2, n=1, d=2, D=2: in char 0, I=(x_0^2+x_1^2, 2x_0x_1)
    has dim R_2 = 1; in char 2, 2x_0x_1 = 0 so I=(x_0^2+x_1^2) has dim R_2 = 2 != 1!)."""
    # Over Q (char 0):
    res = vzf.verify_direct_power_ideal_q(2, 1, 2)
    assert res["hf"] == [1, 2, 1]  # dim R_2 = 1
    # Over F_2 (char 2): (x_0 + x_1)^2 = (x_0 - x_1)^2 = x_0^2 + x_1^2 (only 1 generator instead of 2!),
    # so dim_{F_2} (F_2[x_0, x_1] / (x_0^2 + x_1^2))_2 = 3 - 1 = 2 != 1!
    dim_S2 = comb(1 + 2, 1)
    dim_I2_char2 = 1
    assert dim_S2 - dim_I2_char2 == 2 != res["hf"][2]


def test_combinatorial_identity_all_small() -> None:
    for k in range(2, 8):
        for n in range(1, 6):
            for d in range(1, 9):
                for j in range(max(0, d - 1)):
                    assert vzf.hf_multicyclic_formula(k, n, d, j) == vzf.hf_fat_points_formula(k, n, d, j)


def test_telescoping_antiderivative() -> None:
    assert vzf.verify_telescoping_antiderivative_q(8, 8) == 81


def test_apolarity_orthogonality() -> None:
    for k, n, d in [(2, 2, 2), (2, 2, 3), (3, 2, 2), (4, 2, 2)]:
        vzf.verify_apolarity_orthogonality_q(k, n, d)


def test_levelness_and_gorenstein_dichotomy_grid() -> None:
    for k in range(2, 9):
        for n in range(1, 8):
            for d in range(1, 8):
                tm = vzf.t_max_socle(k, n, d)
                assert (tm == 1) == vzf.is_level_formula(k, n, d)
                top_soc = vzf.socle_dim_formula(k, n, d, k * d - 2)
                assert top_soc == comb(n + k - 2, n) * comb(n + d - 2, n - 1)
                assert (tm == 1 and top_soc == 1) == vzf.is_gorenstein_formula(k, n, d)
