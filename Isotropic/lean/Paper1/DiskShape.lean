import Paper1.Core
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Continuity, scaling and the two branches of the disk in (4.1).
For scaling use sqrt of a square and positivity of r. At the threshold
apply the determinant identity to glue the two branches continuously. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff Topology
namespace Paper1

private theorem entry_continuous (i j : Fin 2) : Continuous (fun A : Mat ↦ A i j) :=
  continuous_id.matrix_elem i j

private theorem det_at_disk_boundary {r : ℝ} (A : Mat) (h : s A + t A = r) :
    A.det = 2 * r * s A - r ^ 2 := by
  calc
    A.det = (s A + t A) * (s A - t A) := (det_moduli A).symm
    _ = 2 * (s A + t A) * s A - (s A + t A)^2 := by ring
    _ = 2 * r * s A - r ^ 2 := by rw [h]

private theorem half_length_scale {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    Real.sqrt ((r * x)^2 + (r * y)^2) / 2 = r * (Real.sqrt (x^2 + y^2) / 2) := by
  rw [show (r * x)^2 + (r * y)^2 = r^2 * (x^2 + y^2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  ring

private theorem moduli_scale {r : ℝ} (hr : 0 ≤ r) (A : Mat) :
    s (r • A) = r * s A ∧ t (r • A) = r * t A := by
  constructor <;>
    simp only [s, t, Matrix.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub] <;>
    exact half_length_scale hr _ _

theorem s_continuous : Continuous s := by
  exact ((((entry_continuous 0 0).add (entry_continuous 1 1)).pow 2).add
    (((entry_continuous 1 0).sub (entry_continuous 0 1)).pow 2)).sqrt.div_const 2

theorem t_continuous : Continuous t := by
  exact ((((entry_continuous 0 0).sub (entry_continuous 1 1)).pow 2).add
    (((entry_continuous 1 0).add (entry_continuous 0 1)).pow 2)).sqrt.div_const 2

theorem disk_continuous : Continuous disk := by
  have hdet : Continuous (fun A : Mat ↦ A.det) := continuous_id.matrix_det
  have hout : Continuous (fun A : Mat ↦ 2 * s A - 1) :=
    (continuous_const.mul s_continuous).sub continuous_const
  exact hdet.if_le hout (s_continuous.add t_continuous) continuous_const
    (fun A h ↦ by simpa using det_at_disk_boundary A h)

theorem disk_inside {r : ℝ} (hr : 0 < r) (A : Mat) (h : s A + t A ≤ r) :
    r ^ 2 * disk (r⁻¹ • A) = A.det := by
  obtain ⟨hs, ht⟩ := moduli_scale (inv_nonneg.mpr hr.le) A
  have hinside : s (r⁻¹ • A) + t (r⁻¹ • A) ≤ 1 := by
    rw [hs, ht, ← mul_add, ← div_eq_inv_mul, div_le_iff₀ hr, one_mul]
    exact h
  rw [disk, ite_eq_left hinside, Matrix.det_smul, Fintype.card_fin]
  field_simp

theorem disk_outside {r : ℝ} (hr : 0 < r) (A : Mat) (h : r ≤ s A + t A) :
    r ^ 2 * disk (r⁻¹ • A) = 2 * r * s A - r ^ 2 := by
  rcases lt_or_eq_of_le h with h | h
  · obtain ⟨hs, ht⟩ := moduli_scale (inv_nonneg.mpr hr.le) A
    have houtside : ¬ s (r⁻¹ • A) + t (r⁻¹ • A) ≤ 1 := by
      rw [hs, ht, ← mul_add, ← div_eq_inv_mul, not_le, lt_div_iff₀ hr, one_mul]
      exact h
    rw [disk, ite_eq_right houtside, hs]
    field_simp
  · rw [disk_inside hr A h.ge, det_at_disk_boundary A h.symm]

end Paper1
