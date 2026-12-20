import Paper1.ContactDefs
import Paper1.Moduli
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The unchanged coefficient of (3.3), for both signs of q. Put L=C*u+q*v
and S=(p-1)*u-(p-2). The proposed plane is S*L-C*(p-1)*(u-1)^2.
For L nonnegative use Bernoulli's inequality; if L and S are both negative,
(p-2)*L ≥ -2*C*u, and (p-1)*((p-2)*(p-1)*(u-1)^2+2*u*S)
= p*S^2+(p-2). -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem fixed_plane_bound {p C q u v : ℝ} (hp : 2 < p)
    (hC : |(p - 2) * q| ≤ p * C) (hv : |v| ≤ u) :
    -(p - 1) * C + p * C * u + (2 - p) * q * v + (p - 1) * q * u * v ≤
      max (u ^ p * (C + q * (v / u))) 0 := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : 0 < p - 1 := by linarith only [hp]
  have hp₂ : 0 < p - 2 := sub_pos.mpr hp
  have hC₀ : 0 ≤ C := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hC) hp₀
  have hu₀ : 0 ≤ u := (abs_nonneg v).trans hv
  let L := C * u + q * v
  let S := (p - 1) * u - (p - 2)
  have hplane :
      -(p - 1) * C + p * C * u + (2 - p) * q * v + (p - 1) * q * u * v =
        S * L - C * (p - 1) * (u - 1)^2 := by
    dsimp only [L, S]
    ring
  rw [hplane]
  rcases hu₀.eq_or_lt with hzero | hu
  · have hv₀ := abs_nonpos_iff.mp (hv.trans_eq hzero.symm)
    subst u
    subst v
    apply le_trans _ (le_max_right _ _)
    dsimp only [L, S]
    nlinarith only [mul_nonneg hC₀ hp₁.le]
  have hprofile : u ^ p * (C + q * (v / u)) = u ^ (p - 1) * L := by
    rw [Real.rpow_sub_one hu.ne']
    dsimp only [L]
    field_simp
  rw [hprofile]
  have hsq : 0 ≤ C * (p - 1) * (u - 1)^2 :=
    mul_nonneg (mul_nonneg hC₀ hp₁.le) (sq_nonneg _)
  by_cases hL : 0 ≤ L
  · have hBern : S ≤ u ^ (p - 1) := by
      have h := one_add_mul_self_le_rpow_one_add (s := u - 1)
        (by linarith only [hu]) (p := p - 1) (by linarith only [hp])
      rw [show 1 + (u - 1) = u by ring] at h
      dsimp only [S]
      nlinarith only [h]
    exact ((sub_le_self _ hsq).trans (mul_le_mul_of_nonneg_right hBern hL)).trans
      (le_max_left _ _)
  by_cases hS : 0 ≤ S
  · exact ((sub_le_self _ hsq).trans
      (mul_nonpos_of_nonneg_of_nonpos hS (le_of_not_ge hL))).trans (le_max_right _ _)
  have habs : |((p - 2) * q) * v| ≤ p * C * u := by
    rw [abs_mul]
    exact mul_le_mul hC hv (abs_nonneg v) (mul_nonneg hp₀.le hC₀)
  have hneg : -(p * C * u) ≤ ((p - 2) * q) * v := (neg_le_neg habs).trans (neg_abs_le _)
  have hLbound : -2 * C * u ≤ (p - 2) * L := by
    dsimp only [L]
    nlinarith only [hneg]
  have hprod := mul_le_mul_of_nonpos_right hLbound (le_of_not_ge hS)
  have hquad : 0 ≤ (p - 2) * (p - 1) * (u - 1)^2 + 2 * u * S := by
    apply nonneg_of_mul_nonneg_right _ hp₁
    calc
      0 ≤ p * S^2 + (p - 2) := add_nonneg (mul_nonneg hp₀.le (sq_nonneg _)) hp₂.le
      _ = _ := by
        dsimp only [S]
        ring
  have hscaled : (p - 2) * (S * L - C * (p - 1) * (u - 1)^2) ≤ 0 := by
    nlinarith only [hprod, mul_nonneg hC₀ hquad]
  exact (nonpos_of_mul_nonpos_right hscaled hp₂).trans (le_max_right _ _)

end Paper1
