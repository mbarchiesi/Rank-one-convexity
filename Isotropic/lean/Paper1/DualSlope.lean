import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Supporting slopes for the infimum of a family of affine functions.
Squeeze the secants from either side. Use the intermediate value theorem to cross
the threshold, and the supporting line there to localize the minimizing argument. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem tilt_derivative {γ w : ℝ → ℝ} (hw : Continuous w)
    (hu : ∀ q r : ℝ, γ r ≤ γ q - (r - q) * w q) (q : ℝ) :
    HasDerivAt γ (-w q) q := by
  have hleft : ∀ᶠ r in 𝓝[<] q, r < q := self_mem_nhdsWithin
  have hright : ∀ᶠ r in 𝓝[>] q, q < r := self_mem_nhdsWithin
  have hleft_limit : Tendsto (fun r ↦ -w r) (𝓝[<] q) (𝓝 (-w q)) :=
    (hw.neg.continuousAt.continuousWithinAt : ContinuousWithinAt (fun r ↦ -w r) (Iio q) q)
  have hright_limit : Tendsto (fun r ↦ -w r) (𝓝[>] q) (𝓝 (-w q)) :=
    (hw.neg.continuousAt.continuousWithinAt : ContinuousWithinAt (fun r ↦ -w r) (Ioi q) q)
  rw [hasDerivAt_iff_tendsto_slope_left_right]
  constructor
  · refine tendsto_const_nhds.squeeze' hleft_limit ?_ ?_
    · filter_upwards [hleft] with r hr
      rw [slope_def_field, le_div_iff_of_neg (sub_neg.mpr hr)]
      nlinarith only [hu q r]
    · filter_upwards [hleft] with r hr
      rw [slope_def_field, div_le_iff_of_neg (sub_neg.mpr hr)]
      nlinarith only [hu r q]
  · refine hright_limit.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [hright] with r hr
      rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hr)]
      nlinarith only [hu r q]
    · filter_upwards [hright] with r hr
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hr)]
      nlinarith only [hu q r]

theorem tilt_crossing {γ w : ℝ → ℝ} (hw : Continuous w)
    (hu : ∀ q r : ℝ, γ r ≤ γ q - (r - q) * w q) {q₀ q₁ κ : ℝ} (hl : q₀ < q₁)
    (h₀ : γ q₀ + κ * q₀ < 0) (h₁ : 0 < γ q₁ + κ * q₁) :
    ∃ q ∈ Ioo q₀ q₁, γ q + κ * q = 0 ∧ w q < κ ∧
      ∀ r < q, γ r + κ * r < 0 := by
  let f := fun q ↦ γ q + κ * q
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun q ↦
    (tilt_derivative hw hu q).continuousAt
  have hf : Continuous f := hγ.add (continuous_const.mul continuous_id)
  obtain ⟨q, hq, hzero⟩ := intermediate_value_Icc hl.le hf.continuousOn
    (show 0 ∈ Icc (f q₀) (f q₁) from ⟨h₀.le, h₁.le⟩)
  have hq₀ : q₀ < q := lt_of_le_of_ne hq.1 fun h ↦ by
    rw [← h] at hzero
    exact h₀.ne hzero
  have hq₁ : q < q₁ := lt_of_le_of_ne hq.2 fun h ↦ by
    rw [h] at hzero
    exact h₁.ne' hzero
  change γ q + κ * q = 0 at hzero
  have hsupport (r : ℝ) : γ r + κ * r ≤ (r - q) * (κ - w q) := by
    nlinarith only [hu q r, hzero]
  have hdiff : 0 < κ - w q :=
    pos_of_mul_pos_right (h₁.trans_le (hsupport q₁)) (sub_nonneg.mpr hq₁.le)
  refine ⟨q, ⟨hq₀, hq₁⟩, hzero, sub_pos.mp hdiff, ?_⟩
  intro r hr
  exact (hsupport r).trans_lt (mul_neg_of_neg_of_pos (sub_neg.mpr hr) hdiff)

end Paper1
