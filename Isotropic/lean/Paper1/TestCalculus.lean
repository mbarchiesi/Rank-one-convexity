import Paper1.Core
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Composition of a smooth periodic field with a linear map on the output.
Use Matrix.mulVecLin and its continuous linear version. Then use the chain
rule at each point. No integrability is needed to transform identical integrands. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff Topology
namespace Paper1

theorem qc_left {F : Mat → ℝ} (h : MorreyQC F) (B : Mat) :
    MorreyQC (fun A ↦ F (B * A)) := by
  intro A φ hs hp
  let L : Plane →L[ℝ] Plane := B.mulVecLin.toContinuousLinearMap
  let ψ : Plane → Plane := L ∘ φ
  have hL (v : Plane) : L v = B.mulVec v := rfl
  have hsψ : ContDiff ℝ ∞ ψ := L.contDiff.comp hs
  have hpψ (j : Fin 2) : Function.Periodic ψ (Pi.single j (1 : ℝ)) := (hp j).comp L
  have hJac (x : Plane) : jac ψ x = B * jac φ x := by
    have hφ := (hs.differentiable (by simp) x).hasFDerivAt
    have hψ : HasFDerivAt ψ (L.comp (fderiv ℝ φ x)) x := L.hasFDerivAt.comp x hφ
    refine Matrix.ext fun i j ↦ ?_
    simp only [jac, Matrix.of_apply, hψ.fderiv, ContinuousLinearMap.comp_apply, hL,
      Matrix.mulVec_apply_eq_sum, Matrix.mul_apply]
  simpa only [hJac, ← Matrix.mul_add] using h (B * A) ψ hsψ hpψ

theorem qc_scale {F : Mat → ℝ} (h : MorreyQC F) {c : ℝ} (hc : 0 ≤ c) (d : ℝ) :
    MorreyQC (fun A ↦ c * F (d • A)) := by
  have hd : MorreyQC (fun A ↦ F (d • A)) := by
    simpa only [smul_mul_assoc, one_mul] using qc_left h (d • (1 : Mat))
  intro A φ hs hp
  simpa only [integral_const_mul] using mul_le_mul_of_nonneg_left (hd A φ hs hp) hc

end Paper1
