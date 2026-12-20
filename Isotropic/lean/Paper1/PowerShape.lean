import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Power term in the radial comparison. Use strict convexity of real powers above
one and strict concavity below one. For the last conjunct divide by u and
use that u^(p-2) grows or tends to zero, according to the sign of p-2. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem comparison_shape {p b l m : ℝ} (hp : 1 < p) (hb : 0 < b)
    (hm : 0 < m * (p - 2)) (hl : p < 2 → 0 < l) :
    let H : ℝ → ℝ := fun u ↦ b + l * u + m * u ^ (p - 1)
    ContinuousOn H (Ici 0) ∧ StrictConvexOn ℝ (Ici 0) H ∧
      H 0 = b ∧ (∃ t > 1, 0 < H t) := by
  dsimp only
  have hp₁ : 0 < p - 1 := sub_pos.mpr hp
  have hsign : (0 < m ∧ 2 < p) ∨ (m < 0 ∧ p < 2) := by
    rcases mul_pos_iff.mp hm with ⟨hm₀, hp₂⟩ | ⟨hm₀, hp₂⟩
    · exact Or.inl ⟨hm₀, sub_pos.mp hp₂⟩
    · exact Or.inr ⟨hm₀, sub_neg.mp hp₂⟩
  refine ⟨?_, ?_, by simp [Real.zero_rpow hp₁.ne'], ?_⟩
  · have hc : Continuous (fun u : ℝ ↦ b + l * u + m * u ^ (p - 1)) :=
      (continuous_const.add (continuous_const.mul continuous_id)).add
        (continuous_const.mul (Real.continuous_rpow_const hp₁.le))
    exact hc.continuousOn
  · refine ⟨convex_Ici 0, ?_⟩
    intro x hx y hy hxy a c ha hc hac
    simp only [smul_eq_mul]
    have hpower :
        m * (a * x + c * y) ^ (p - 1) < m * (a * x ^ (p - 1) + c * y ^ (p - 1)) := by
      rcases hsign with ⟨hm₀, hp₂⟩ | ⟨hm₀, hp₂⟩
      · have hp' : 1 < p - 1 := by linarith only [hp₂]
        exact mul_lt_mul_of_pos_left ((strictConvexOn_rpow hp').2 hx hy hxy ha hc hac) hm₀
      · have hp' : p - 1 < 1 := by linarith only [hp₂]
        exact mul_lt_mul_of_neg_left ((Real.strictConcaveOn_rpow hp₁ hp').2 hx hy hxy ha hc hac) hm₀
    have hconstant : a * b + c * b = b := by rw [← add_mul, hac, one_mul]
    nlinarith only [hpower, hconstant]
  · have hlarge : ∀ᶠ t : ℝ in atTop, -l < m * t ^ (p - 2) := by
      rcases hsign with ⟨hm₀, hp₂⟩ | ⟨_, hp₂⟩
      · exact ((tendsto_rpow_atTop (sub_pos.mpr hp₂)).const_mul_atTop hm₀).eventually_gt_atTop (-l)
      · have hlim : Tendsto (fun t : ℝ ↦ t ^ (p - 2)) atTop (𝓝 0) := by
          rw [show p - 2 = -(2 - p) by ring]
          exact tendsto_rpow_neg_atTop (sub_pos.mpr hp₂)
        have hmul : Tendsto (fun t : ℝ ↦ m * t ^ (p - 2)) atTop (𝓝 0) := by
          simpa only [mul_zero] using hlim.const_mul m
        exact hmul.eventually (lt_mem_nhds (neg_lt_zero.mpr (hl hp₂)))
    obtain ⟨t, ht, hpow⟩ := ((eventually_gt_atTop (1 : ℝ)).and hlarge).exists
    have ht₀ := zero_lt_one.trans ht
    refine ⟨t, ht, ?_⟩
    rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one ht₀.ne']
    have hcoef : 0 < l + m * t ^ (p - 2) := by linarith only [hpow]
    nlinarith only [hb, mul_pos hcoef ht₀]

end Paper1
