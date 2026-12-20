import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.IntermediateValue

/-! Two roots for a strict convex function on the half-line.
Use IVT twice, strict convexity in the middle, and the chord inequality
linking an exterior point to 1 to prove positivity on both exterior intervals. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem two_roots {H : ℝ → ℝ} (hc : ContinuousOn H (Ici 0))
    (hs : StrictConvexOn ℝ (Ici 0) H) (h₀ : 0 < H 0) (h₁ : H 1 < 0)
    (ht : ∃ t > 1, 0 < H t) :
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧ H r = 0 ∧ H R = 0 ∧
      (∀ u ∈ Ioo r R, H u < 0) ∧ (∀ u ∈ Ico 0 r, 0 < H u) ∧
      (∀ u > R, 0 < H u) ∧ (DifferentiableAt ℝ H R → 0 < deriv H R) := by
  have hone : (1 : ℝ) ∈ Ici 0 := (zero_le_one : (0 : ℝ) ≤ 1)
  have hcLeft : ContinuousOn H (Icc 0 1) := hc.mono fun _ hu ↦ hu.1
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Ioo' (zero_le_one : (0 : ℝ) ≤ 1) hcLeft
    (show (0 : ℝ) ∈ Ioo (H 1) (H 0) from ⟨h₁, h₀⟩)
  obtain ⟨t, ht1, htpos⟩ := ht
  have hcRight : ContinuousOn H (Icc 1 t) := hc.mono fun _ hu ↦ zero_le_one.trans hu.1
  obtain ⟨R, hR, hR0⟩ := intermediate_value_Ioo ht1.le hcRight
    (show (0 : ℝ) ∈ Ioo (H 1) (H t) from ⟨h₁, htpos⟩)
  have hrMem : r ∈ Ici 0 := hr.1.le
  have hRMem : R ∈ Ici 0 := hone.trans hR.1.le
  have hrR : r < R := hr.2.trans hR.1
  refine ⟨r, R, hr.1, hr.2, hR.1, hr0, hR0, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have h := hs.secant_strict_mono_aux1 hrMem hRMem hu.1 hu.2
    rw [hr0, hR0, mul_zero, mul_zero, add_zero] at h
    exact neg_of_mul_neg_right h (sub_nonneg.mpr hrR.le)
  · intro u hu
    have h := hs.convexOn.secant_mono_aux1 (show u ∈ Ici 0 from hu.1) hone hu.2 hr.2
    rw [hr0, mul_zero] at h
    have hneg : (r - u) * H 1 < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hu.2) h₁
    have hpos : 0 < (1 - r) * H u := by linarith
    exact pos_of_mul_pos_right hpos (sub_nonneg.mpr hr.2.le)
  · intro u hu
    have huMem : u ∈ Ici 0 := hRMem.trans hu.le
    have h := hs.convexOn.secant_mono_aux1 hone huMem hR.1 hu
    rw [hR0, mul_zero] at h
    have hneg : (u - R) * H 1 < 0 := mul_neg_of_pos_of_neg (sub_pos.mpr hu) h₁
    have hpos : 0 < (R - 1) * H u := by linarith
    exact pos_of_mul_pos_right hpos (sub_nonneg.mpr hR.1.le)
  · intro hd
    simpa only [slope_def_field, hr0, hR0, sub_self, zero_div] using
      hs.slope_lt_deriv hrMem hRMem hrR hd

end Paper1
