import Paper1.Interior
import Paper1.SupportDefs
import Paper1.Blocks
import Paper1.WeakBE

/-! Convex minorants on lifted matrices and continuous quasiconvex minorants
at all matrices having prescribed normalized signed singular values. -/

noncomputable section
open Set
open scoped Matrix.Norms.Frobenius
namespace Paper1

def PcContact (F : Mat → ℝ) (z : ℝ) : Prop :=
  ∃ G : Mat × ℝ → ℝ, ConvexOn ℝ univ G ∧ (∀ A : Mat, G (A, A.det) ≤ F A) ∧
    ∀ A : Mat, s A + t A = 1 → s A - t A = z → G (A, A.det) = F A

def QcContact (F : Mat → ℝ) (z : ℝ) : Prop :=
  ∃ G : Mat → ℝ, Continuous G ∧ MorreyQC G ∧ (∀ A : Mat, G A ≤ F A) ∧
    ∀ A : Mat, s A + t A = 1 → s A - t A = z → G A = F A

def reflection : Mat := !![1, 0; 0, -1]
def mirror (F : Mat → ℝ) (A : Mat) : ℝ := F (reflection * A)

theorem reflection_sq : reflection * reflection = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, reflection]

theorem reflection_det : reflection.det = -1 := by simp [reflection, Matrix.det_fin_two]

theorem mirror_twice (F : Mat → ℝ) : mirror (mirror F) = F := by
  funext A
  simp [mirror, ← mul_assoc, reflection_sq]

theorem s_reflect (A : Mat) : s (reflection * A) = t A := by
  simp only [s, t, reflection, Matrix.mul_apply, Fin.sum_univ_two]
  simp
  congr 2
  ring

theorem t_reflect (A : Mat) : t (reflection * A) = s A := by
  rw [← s_reflect, ← mul_assoc, reflection_sq, one_mul]

end Paper1
