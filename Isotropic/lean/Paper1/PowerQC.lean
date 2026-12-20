import Paper1.GlueDefs
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Apply two_s_qc and its reflection to the same test and add the inequalities. Then apply scalar Jensen on the probability cell for the nonnegative sum raised to p. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem power_qc (ha : DiskQC) {p : ℝ} (hp : 1 < p) :
    MorreyQC (onCone (fun u _ ↦ u ^ p)) := by
  intro A φ hφ hper
  let C : Set Plane := Icc 0 1
  let X (x : Plane) := A + jac φ x
  let U (B : Mat) := s B + t B
  have hU (B : Mat) : 0 ≤ U B := by
    unfold U s t
    positivity
  have hUc : Continuous U := s_continuous.add t_continuous
  have hqt : MorreyQC (fun B ↦ 2 * t B) := by
    simpa only [s_reflect] using qc_left (two_s_qc ha) reflection
  have hs : 2 * s A ≤ ∫ x in C, 2 * s (X x) := two_s_qc ha A φ hφ hper
  have ht : 2 * t A ≤ ∫ x in C, 2 * t (X x) := hqt A φ hφ hper
  have his : IntegrableOn (fun x ↦ s (X x)) C volume := cell_integrable s_continuous A hφ
  have hit : IntegrableOn (fun x ↦ t (X x)) C volume := cell_integrable t_continuous A hφ
  have hsum : U A ≤ ∫ x in C, U (X x) := by
    rw [integral_const_mul] at hs ht
    change s A + t A ≤ ∫ x in C, (s (X x) + t (X x))
    rw [integral_add his hit]
    linarith only [hs, ht]
  have : IsProbabilityMeasure ((volume : Measure Plane).restrict C) :=
    ⟨by simp only [Measure.restrict_apply_univ, C, volume_cell]⟩
  have hp0 : 0 ≤ p := zero_le_one.trans hp.le
  have hpower : Continuous (fun r : ℝ ↦ r ^ p) := Real.continuous_rpow_const hp0
  have hj : (∫ x in C, U (X x)) ^ p ≤ ∫ x in C, (U (X x)) ^ p :=
    (convexOn_rpow hp.le).map_integral_le hpower.continuousOn isClosed_Ici
      (Eventually.of_forall (fun x ↦ hU (X x)))
      (cell_integrable hUc A hφ)
      (cell_integrable (hpower.comp hUc) A hφ)
  change U A ^ p ≤ ∫ x in C, (U (X x)) ^ p
  exact (Real.rpow_le_rpow (hU A) hsum hp0).trans hj

end Paper1
