import Paper1.ContactDefs
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Expand the polynomial times r^(p-3) as -r^(p-1) + (u+v)*r^(p-2)
- u*v*r^(p-3). Integrate each power from R to u using integral_rpow
or an explicit primitive, then clear the nonzero denominators. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology Interval
namespace Paper1

theorem kernel_integral {p R u : ℝ} (hp : 1 < p) (hp₂ : p ≠ 2) (hR : 0 < R)
    (hu : R ≤ u) (v : ℝ) :
    (p - 1) * (p - 2) * (∫ r in R..u, (u - r) * (r - v) * r ^ (p - 3)) =
      -((p - 1) * (p - 2) / p) * (u ^ p - R ^ p) +
      (p - 2) * (u + v) * (u ^ (p - 1) - R ^ (p - 1)) -
      (p - 1) * u * v * (u ^ (p - 2) - R ^ (p - 2)) := by
  have hzero : (0 : ℝ) ∉ [[R, u]] := by
    rw [Set.uIcc_of_le hu]
    exact fun h ↦ hR.not_ge h.1
  have hexpand :
      (∫ r in R..u, (u - r) * (r - v) * r ^ (p - 3)) =
        ∫ r in R..u, -(r ^ (p - 1)) + (u + v) * r ^ (p - 2) - u * v * r ^ (p - 3) := by
    apply intervalIntegral.integral_congr
    intro r hr
    dsimp only
    rw [Set.uIcc_of_le hu] at hr
    have hr₀ := hR.trans_le hr.1
    have hp₂r : r ^ (p - 2) = r ^ (p - 3) * r := by
      rw [show p - 2 = p - 3 + 1 by ring, Real.rpow_add_one hr₀.ne']
    have hp₁r : r ^ (p - 1) = r ^ (p - 2) * r := by
      rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one hr₀.ne']
    rw [hp₁r, hp₂r]
    ring
  have hint (k : ℝ) : IntervalIntegrable (fun r : ℝ ↦ r ^ k) volume R u :=
    intervalIntegral.intervalIntegrable_rpow (Or.inr hzero)
  have h₁ : IntervalIntegrable (fun r : ℝ ↦ -(r ^ (p - 1))) volume R u :=
    (hint (p - 1)).neg
  have h₂ := (hint (p - 2)).const_mul (u + v)
  have h₃ := (hint (p - 3)).const_mul (u * v)
  have hpow (k : ℝ) (hk : k ≠ -1) :
      (∫ r in R..u, r ^ k) = (u ^ (k + 1) - R ^ (k + 1)) / (k + 1) :=
    integral_rpow (Or.inr ⟨hk, hzero⟩)
  rw [hexpand, intervalIntegral.integral_sub (h₁.add h₂) h₃,
    intervalIntegral.integral_add h₁ h₂, intervalIntegral.integral_neg,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    hpow (p - 1) (by linarith only [hp]), hpow (p - 2) (by linarith only [hp]),
    hpow (p - 3) (by intro hp'; apply hp₂; linarith only [hp']),
    show p - 1 + 1 = p by ring, show p - 2 + 1 = p - 1 by ring,
    show p - 3 + 1 = p - 2 by ring]
  have hp₀ : p ≠ 0 := (zero_lt_one.trans hp).ne'
  have hp₁ : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  have hp₂' : p - 2 ≠ 0 := sub_ne_zero.mpr hp₂
  field_simp [hp₀, hp₁, hp₂']

end Paper1
