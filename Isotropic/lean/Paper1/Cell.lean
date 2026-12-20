import Mathlib.MeasureTheory.Integral.Bochner.Set
import Paper1.Core
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Continuity of the gradient and compactness of the test domain. Use the
continuous derivative of a C-infinity test, continuous applications,
and integration of continuous maps on a compact set. Prove stability under
local uniform limits by bounded convergence or a uniform integral estimate. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff Topology
namespace Paper1

theorem jac_continuous {φ : Plane → Plane} (hs : ContDiff ℝ ∞ φ) :
    Continuous (jac φ) := by
  have hD : Continuous (fderiv ℝ φ) := hs.continuous_fderiv (by simp)
  refine continuous_matrix fun i j ↦ ?_
  let v : Plane := Pi.single j (1 : ℝ)
  have hv : Continuous (fun _ : Plane ↦ v) := continuous_const
  have hDj : Continuous (fun x : Plane ↦ fderiv ℝ φ x v) := hD.clm_apply hv
  exact (continuous_apply i).comp hDj

theorem cell_integrable {F : Mat → ℝ} (hc : Continuous F)
    (A : Mat) {φ : Plane → Plane} (hs : ContDiff ℝ ∞ φ) :
    IntegrableOn (fun x ↦ F (A + jac φ x)) (Icc (0 : Plane) 1) volume := by
  have h : Continuous (fun x ↦ F (A + jac φ x)) :=
    hc.comp (continuous_const.add (jac_continuous hs))
  exact h.continuousOn.integrableOn_compact isCompact_Icc

theorem qc_limit {F : Mat → ℝ} (hc : Continuous F) {G : ℕ → Mat → ℝ}
    (hg : ∀ n, Continuous (G n)) (hq : ∀ n, MorreyQC (G n))
    (hl : ∀ K : Set Mat, IsCompact K → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ n in atTop, ∀ A ∈ K, |G n A - F A| ≤ ε) : MorreyQC F := by
  intro A φ hs hp
  let C : Set Plane := Icc 0 1
  let p (x : Plane) : Mat := A + jac φ x
  change F A ≤ ∫ x in C, F (p x)
  by_contra! hbad
  let ε := (F A - ∫ x in C, F (p x)) / 3
  have hε : 0 < ε := by
    dsimp only [ε]
    linarith
  have hC : IsCompact C := isCompact_Icc
  have hpcont : Continuous p := continuous_const.add (jac_continuous hs)
  let K := ({A} : Set Mat) ∪ p '' C
  have hK : IsCompact K := isCompact_singleton.union (hC.image hpcont)
  obtain ⟨n, hn⟩ := (hl K hK ε hε).exists
  have hpt := (abs_le.mp (hn A (Or.inl (mem_singleton A)))).1
  have hqn : G n A ≤ ∫ x in C, G n (p x) := hq n A φ hs hp
  have hF : IntegrableOn (fun x ↦ F (p x)) C volume := cell_integrable hc A hs
  have hG : IntegrableOn (fun x ↦ G n (p x)) C volume := cell_integrable (hg n) A hs
  have hconst : IntegrableOn (fun _ : Plane ↦ ε) C volume :=
    continuousOn_const.integrableOn_compact hC
  have hmono : (∫ x in C, G n (p x)) ≤ ∫ x in C, (F (p x) + ε) := by
    refine setIntegral_mono_on hG (hF.add hconst) hC.measurableSet ?_
    intro x hx
    have h := (abs_le.mp (hn (p x) (Or.inr (mem_image_of_mem p hx)))).2
    change G n (p x) ≤ F (p x) + ε
    linarith
  have hmeasure : volume.real C = 1 := by simp [C, Measure.real, volume_cell]
  rw [integral_add hF hconst, setIntegral_const, hmeasure, one_smul] at hmono
  dsimp only [ε] at hpt hmono
  linarith

end Paper1
