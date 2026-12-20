import Paper1.Moduli
import Mathlib.Analysis.SpecificLimits.Basic
import Paper1.TestCalculus
import Paper1.DiskShape
import Paper1.Cell

/-! Consequences of the disk inequality for a single periodic test.
Use a large radius for the entire compact test image, then reflect
the output to recover the reverse determinant inequality. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff Topology
namespace Paper1

def diskRadius (r : ℝ) (A : Mat) : ℝ := r ^ 2 * disk (r⁻¹ • A)
def diskExcess (r : ℝ) (A : Mat) : ℝ := diskRadius r A - A.det

theorem diskRadius_continuous (r : ℝ) : Continuous (diskRadius r) := by
  have hs : Continuous (fun A : Mat ↦ r⁻¹ • A) :=
    (continuous_id : Continuous (id : Mat → Mat)).const_smul r⁻¹
  exact continuous_const.mul (disk_continuous.comp hs)

theorem diskRadius_qc (ha : DiskQC) (r : ℝ) : MorreyQC (diskRadius r) :=
  qc_scale ha (sq_nonneg r) r⁻¹

theorem determinant_qc (ha : DiskQC) : MorreyQC (fun A ↦ A.det) := by
  intro A φ hs hp
  let X := fun x ↦ A + jac φ x
  let U := fun M : Mat ↦ s M + t M
  have hc : Continuous (U ∘ X) :=
    (s_continuous.add t_continuous).comp (continuous_const.add (jac_continuous hs))
  obtain ⟨x, _, hm⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : Plane) 1).Nonempty from ⟨0, left_mem_Icc.mpr (by intro i; exact zero_le_one)⟩)
    hc.continuousOn
  let r := max 1 (max (U A) (U (X x)))
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hA : diskRadius r A = A.det :=
    disk_inside hr A ((le_max_left _ _).trans (le_max_right _ _))
  have hy : ∀ y ∈ Icc (0 : Plane) 1, diskRadius r (X y) = (X y).det :=
    fun y h ↦ disk_inside hr _ ((isMaxOn_iff.mp hm y h).trans
      ((le_max_right _ _).trans (le_max_right _ _)))
  have hi := diskRadius_qc ha r A φ hs hp
  rw [hA] at hi
  exact hi.trans_eq (setIntegral_congr_fun measurableSet_Icc hy)

theorem determinant_mean (ha : DiskQC) (A : Mat) (φ : Plane → Plane) (hs : ContDiff ℝ ∞ φ)
    (hp : ∀ i : Fin 2, Function.Periodic φ (Pi.single i (1 : ℝ))) :
    (∫ x in Icc (0 : Plane) 1, (A + jac φ x).det) = A.det := by
  let S : Mat := !![1, 0; 0, -1]
  have hS : S.det = -1 := by simp [S, Matrix.det_fin_two]
  have h := qc_left (determinant_qc ha) S A φ hs hp
  simp only [Matrix.det_mul, hS, neg_one_mul, integral_neg, neg_le_neg_iff] at h
  exact le_antisymm h (determinant_qc ha A φ hs hp)

theorem diskExcess_qc (ha : DiskQC) (r : ℝ) : MorreyQC (diskExcess r) := by
  intro A φ hs hp
  have hdet : Continuous (fun B : Mat ↦ B.det) := continuous_id.matrix_det
  simp only [diskExcess]
  rw [integral_sub (cell_integrable (diskRadius_continuous r) A hs)
    (cell_integrable hdet A hs), determinant_mean ha A φ hs hp]
  exact sub_le_sub_right (diskRadius_qc ha r A φ hs hp) _

theorem diskRadius_error {r : ℝ} (hr : 0 < r) (A : Mat) :
    |r⁻¹ * diskRadius r A - 2 * s A| ≤ 3 * r := by
  rcases le_total (s A + t A) r with h | h
  · have hs : 0 ≤ s A := by unfold s; positivity
    have ht : 0 ≤ t A := by unfold t; positivity
    have hd := (det_le_u_sq A).trans (pow_le_pow_left₀ (add_nonneg hs ht) h 2)
    have hb : |r⁻¹ * A.det| ≤ r := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, ← sq]
      exact hd
    unfold diskRadius
    rw [disk_inside hr A h]
    obtain ⟨hl, hu⟩ := abs_le.mp hb
    rw [abs_le]
    constructor <;> linarith
  · unfold diskRadius
    rw [disk_outside hr A h, show r⁻¹ * (2 * r * s A - r ^ 2) - 2 * s A = -r by
      field_simp
      ring, abs_neg, abs_of_pos hr]
    linarith

theorem two_s_qc (ha : DiskQC) : MorreyQC (fun A ↦ 2 * s A) := by
  let r (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hr (n : ℕ) : 0 < r n := by unfold r; positivity
  let G (n : ℕ) := fun A ↦ (r n)⁻¹ * diskRadius (r n) A
  have hc (n : ℕ) : Continuous (G n) := continuous_const.mul (diskRadius_continuous (r n))
  have hq (n : ℕ) : MorreyQC (G n) := by
    simpa only [one_smul, G] using qc_scale (diskRadius_qc ha (r n)) (inv_pos.mpr (hr n)).le 1
  refine qc_limit (continuous_const.mul s_continuous) hc hq ?_
  intro K _ ε hε
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [ht.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 3 by positivity))]
    with n hn
  exact fun A _ ↦ (diskRadius_error (hr n) A).trans (by linarith)

end Paper1
