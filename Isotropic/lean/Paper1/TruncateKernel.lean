import Paper1.ContactDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! Use disk_inside and disk_outside for the excess formula, and det_moduli.
The kernel vanishes beyond u. Restrict its integral to [R,u] if u≥R
using intervalIntegral.integral_add_adjacent_intervals and compactness.
The max makes the real-power weight continuous at all r. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem disk_excess_formula {r : ℝ} (hr : 0 < r) (A : Mat) :
    diskExcess r A = max (s A + t A - r) 0 * (r - (s A - t A)) := by
  by_cases h : s A + t A ≤ r
  · rw [diskExcess, diskRadius, disk_inside hr A h, max_eq_right (sub_nonpos.mpr h)]
    simp
  · have h' : r ≤ s A + t A := (lt_of_not_ge h).le
    rw [diskExcess, diskRadius, disk_outside hr A h', max_eq_left (sub_nonneg.mpr h'),
      ← det_moduli A]
    ring

theorem kernel_restrict {R M p u v : ℝ} (hR : 0 < R) (hM : R ≤ M) (hu : u ≤ M) :
    (∫ r in R..M, max (u - r) 0 * (r - v) * (max R r) ^ (p - 3)) =
      if u ≤ R then 0 else ∫ r in R..u, (u - r) * (r - v) * r ^ (p - 3) := by
  let K : ℝ → ℝ := fun r ↦ max (u - r) 0 * (r - v) * (max R r) ^ (p - 3)
  have hzero {a b : ℝ} (hab : a ≤ b) (hua : u ≤ a) : (∫ r in a..b, K r) = 0 := by
    calc
      (∫ r in a..b, K r) = ∫ _ in a..b, (0 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro r hr
        rw [uIcc_of_le hab, mem_Icc] at hr
        simp [K, max_eq_right (sub_nonpos.mpr (hua.trans hr.1))]
      _ = 0 := by simp
  change (∫ r in R..M, K r) = _
  by_cases h : u ≤ R
  · rw [ite_eq_left h]
    exact hzero hM h
  · have hRu : R ≤ u := (lt_of_not_ge h).le
    have hweight : Continuous (fun r : ℝ ↦ (max R r) ^ (p - 3)) :=
      (continuous_const.max continuous_id).rpow_const fun r ↦
        Or.inl (ne_of_gt (hR.trans_le (le_max_left R r)))
    have hK : Continuous K :=
      (((continuous_const.sub continuous_id).max continuous_const).mul
        (continuous_id.sub continuous_const)).mul hweight
    have hcut : (∫ r in R..u, K r) = ∫ r in R..u, (u - r) * (r - v) * r ^ (p - 3) := by
      apply intervalIntegral.integral_congr
      intro r hr
      rw [uIcc_of_le hRu, mem_Icc] at hr
      dsimp [K]
      rw [max_eq_left (sub_nonneg.mpr hr.2), max_eq_right hr.1]
    rw [ite_eq_right h, ← intervalIntegral.integral_add_adjacent_intervals
      (hK.intervalIntegrable R u) (hK.intervalIntegrable u M), hzero hu le_rfl, add_zero, hcut]

end Paper1
