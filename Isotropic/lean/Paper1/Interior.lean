import Paper1.DiskShape
import Paper1.Profile

/-! The contact set with both moduli positive is dense, including at the origin. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

def interiorMatrices : Set Mat := {A | |s A - t A| < s A + t A}

theorem moduli_bound (A : Mat) : |s A - t A| ≤ s A + t A := by
  have hs : 0 ≤ s A := by unfold s; positivity
  have ht : 0 ≤ t A := by unfold t; positivity
  rw [abs_le]
  constructor <;> linarith

theorem interior_dense : Dense interiorMatrices := by
  intro A
  let E : Mat := !![1, 0; 0, 0]
  let M := fun r : ℝ ↦ A + r • E
  have hM : Continuous M := continuous_const.add (continuous_id.smul continuous_const)
  have ht : Tendsto M (𝓝[>] (0 : ℝ)) (𝓝 A) := by
    simpa [M] using ((hM.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ))))
  apply mem_closure_of_tendsto ht
  have nz (c : ℝ) : ∀ᶠ r in 𝓝[>] (0 : ℝ), c + r ≠ 0 := by
    by_cases h : c = 0
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [h, zero_add]
      exact (show 0 < r from hr).ne'
    have hc : Continuous (fun r : ℝ ↦ c + r) := continuous_const.add continuous_id
    exact (hc.continuousAt.eventually_ne (by simpa using h)).filter_mono nhdsWithin_le_nhds
  filter_upwards [nz (A 0 0 + A 1 1), nz (A 0 0 - A 1 1)] with r h₁ h₂
  have hp : 0 < s (M r) := by
    have h : (M r) 0 0 + (M r) 1 1 ≠ 0 := by simpa [M, E, add_right_comm] using h₁
    unfold s
    positivity
  have hn : 0 < t (M r) := by
    have h : (M r) 0 0 - (M r) 1 1 ≠ 0 := by
      simpa [M, E, sub_eq_add_neg, add_right_comm] using h₂
    unfold t
    positivity
  change |s (M r) - t (M r)| < s (M r) + t (M r)
  rw [abs_lt]
  constructor <;> linarith

end Paper1
