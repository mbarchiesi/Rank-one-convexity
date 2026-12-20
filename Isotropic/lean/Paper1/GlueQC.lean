import Paper1.GlueKernel
import Paper1.GlueAlgebra
import Paper1.KernelIntegral

/-! Compact version of the supporting integrand representation.
For each fixed test, a large finite radius gives exactly the same values. -/

noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace Paper1

theorem glue_qc (ha : DiskQC) {p a b l m R c : ℝ} (hp : 1 < p) (hb : 0 ≤ b)
    (hm : 0 < m * (p - 2)) (hR : 0 < R) (hH : comparisonH p b l m R = 0)
    (hd : 0 < l + m * (p - 1) * R ^ (p - 2))
    (hg : ∀ v, ray p m R v - supportPlane a b l R v = c) :
    MorreyQC (onCone (glue p a b l m R c)) := by
  have hp₂ : p ≠ 2 := by
    rintro rfl
    simp at hm
  have hw : 0 ≤ m * ((p - 1) * (p - 2)) := by
    rw [mul_comm (p - 1), ← mul_assoc]
    exact mul_nonneg hm.le (sub_nonneg.mpr hp.le)
  apply qc_on_bounded
  intro M _
  let N := max R M
  have hN : R ≤ N := le_max_left _ _
  have hc := ((plane_cqc ha a l hb).add ((excess_cqc ha R).mul hd.le)).add
    ((kernel_cqc ha p hR hN).mul hw)
  refine ⟨_, hc.2, ?_⟩
  intro A hA
  have hu : s A + t A ≤ N := hA.trans (le_max_right _ _)
  simp only [onCone, disk_excess_formula hR, kernel, kernel_restrict hR hN hu, glue]
  by_cases h : s A + t A ≤ R
  · simp [h, max_eq_right (sub_nonpos.mpr h)]
  · have hlt := lt_of_not_ge h
    rw [if_neg h, if_neg h, max_eq_left (sub_nonneg.mpr hlt.le), mul_assoc m ((p - 1) * (p - 2)),
      kernel_integral hp hp₂ hR hlt.le]
    exact glue_algebra hp hR hlt.le hH (hg _)

end Paper1
