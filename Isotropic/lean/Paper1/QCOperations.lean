import Paper1.GlueDefs
import Paper1.QcIntegral

/-! Operations on continuous quasiconvex integrands on matrices. -/

noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace Paper1

def CQC (F : Mat → ℝ) : Prop := Continuous F ∧ MorreyQC F

theorem CQC.add {F G : Mat → ℝ} (hf : CQC F) (hg : CQC G) :
    CQC (fun A ↦ F A + G A) := by
  refine ⟨hf.1.add hg.1, ?_⟩
  intro A φ hs hp
  rw [integral_add (cell_integrable hf.1 A hs) (cell_integrable hg.1 A hs)]
  exact add_le_add (hf.2 A φ hs hp) (hg.2 A φ hs hp)

theorem CQC.mul {F : Mat → ℝ} (hf : CQC F) {c : ℝ} (hc : 0 ≤ c) :
    CQC (fun A ↦ c * F A) := by
  exact ⟨continuous_const.mul hf.1, by simpa only [one_smul] using qc_scale hf.2 hc 1⟩

theorem CQC.reflect {F : Mat → ℝ} (hf : CQC F) : CQC (mirror F) :=
  ⟨hf.1.comp (continuous_const.mul continuous_id), qc_left hf.2 reflection⟩

theorem det_cqc (ha : DiskQC) (l : ℝ) : CQC (fun A ↦ l * A.det) := by
  have hdet : Continuous (fun A : Mat ↦ A.det) := continuous_id.matrix_det
  refine ⟨continuous_const.mul hdet, ?_⟩
  intro A φ hs hp
  rw [integral_const_mul, determinant_mean ha A φ hs hp]

theorem plane_formula (a b l : ℝ) :
    onCone (supportPlane a b l) = fun A ↦ a + b * (2 * s A) + l * A.det := by
  funext A
  rw [onCone, supportPlane, ← det_moduli A]
  ring

theorem plane_cqc (ha : DiskQC) (a l : ℝ) {b : ℝ} (hb : 0 ≤ b) :
    CQC (onCone (supportPlane a b l)) := by
  have hc : CQC (fun _ ↦ a) := ⟨continuous_const, qc_const a⟩
  have hs : CQC (fun A ↦ 2 * s A) := ⟨continuous_const.mul s_continuous, two_s_qc ha⟩
  rw [plane_formula]
  exact (hc.add (hs.mul hb)).add (det_cqc ha l)

theorem excess_cqc (ha : DiskQC) (r : ℝ) : CQC (diskExcess r) :=
  ⟨(diskRadius_continuous r).sub continuous_id.matrix_det, diskExcess_qc ha r⟩

theorem integral_cqc {R M : ℝ} (h : R ≤ M) {f : ℝ → Mat → ℝ}
    (hc : Continuous (Function.uncurry f)) (hq : ∀ r ∈ Icc R M, MorreyQC (f r)) :
    CQC (fun A ↦ ∫ r in R..M, f r A) := by
  refine ⟨?_, qc_integral h hc hq⟩
  let : FirstCountableTopology ℝ := inferInstance
  let : FirstCountableTopology (Fin 2 → ℝ) := inferInstance
  let : FirstCountableTopology Mat := (inferInstance : FirstCountableTopology (Fin 2 → Fin 2 → ℝ))
  let : LocallyCompactSpace ℝ := inferInstance
  let : LocallyCompactSpace (Fin 2 → ℝ) := inferInstance
  let : LocallyCompactSpace Mat := (inferInstance : LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  have hparam : Continuous (Function.uncurry (fun A r ↦ f r A)) :=
    hc.comp continuous_swap
  simp_rw [intervalIntegral.integral_of_le h, ← integral_Icc_eq_integral_Ioc]
  exact continuous_parametric_integral_of_continuous (X := Mat)
    (μ := (volume : Measure ℝ)) hparam isCompact_Icc

end Paper1
