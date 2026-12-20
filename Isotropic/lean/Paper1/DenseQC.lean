import Paper1.Envelope
import Paper1.Blocks
import Mathlib.Analysis.Convex.Continuous

/-! At a contact, apply the QC inequality for its continuous minorant and
compare integrals using cell_integrable. For fixed test, the right side is
continuous in the base matrix by compact parameter-dependent integration
or dominated convergence on the product of a compact ball and the test cell. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem qc_dense {D : Set Mat} (hd : Dense D) {F : Mat → ℝ} (hc : Continuous F)
    (hs : ∀ A ∈ D, ∃ G : Mat → ℝ, Continuous G ∧ MorreyQC G ∧
      (∀ B : Mat, G B ≤ F B) ∧ G A = F A) : MorreyQC F := by
  intro A φ hφ hper
  let I : Mat → ℝ := fun B ↦ ∫ x in Icc (0 : Plane) 1, F (B + jac φ x)
  have hparam : Continuous (Function.uncurry
      (fun (B : Mat) (x : Plane) ↦ F (B + jac φ x))) :=
    hc.comp (continuous_fst.add ((jac_continuous hφ).comp continuous_snd))
  have hI : Continuous I := by
    let : FirstCountableTopology ℝ := inferInstance
    let : FirstCountableTopology (Fin 2 → ℝ) := inferInstance
    let : FirstCountableTopology Mat := (inferInstance : FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
    let : LocallyCompactSpace ℝ := inferInstance
    let : LocallyCompactSpace (Fin 2 → ℝ) := inferInstance
    let : LocallyCompactSpace Mat := (inferInstance : LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
    exact continuous_parametric_integral_of_continuous (X := Mat)
      (μ := (volume : Measure Plane)) hparam isCompact_Icc
  have hclosed : IsClosed {B : Mat | F B ≤ I B} := isClosed_le hc hI
  have hD : D ⊆ {B : Mat | F B ≤ I B} := by
    intro B hB
    obtain ⟨G, hGc, hGq, hlow, htouch⟩ := hs B hB
    change F B ≤ I B
    rw [← htouch]
    exact (hGq B φ hφ hper).trans
      (setIntegral_mono (cell_integrable hGc B hφ) (cell_integrable hc B hφ) fun x ↦ hlow (B + jac φ x))
  exact closure_minimal hD hclosed (hd A)

end Paper1
