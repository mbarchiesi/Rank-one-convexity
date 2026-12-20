import Mathlib.Tactic.FinCases
import Paper1.Core
import Paper1.Rotation

/-! Reduction to the signed profile of §2.1, including the zero matrix. -/

noncomputable section

open Set
namespace Paper1

def profile (F : Mat → ℝ) (w : ℝ) : ℝ := F !![1, 0; 0, w]

theorem profile_convex {F : Mat → ℝ} (h : RankOneConvex F) :
    ConvexOn ℝ univ (profile F) := by
  let A : Mat := !![1, 0; 0, 0]
  let H : Mat := !![0, 0; 0, 1]
  have he (z : ℝ) : A + z • H = !![1, 0; 0, z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, H]
  have hc := h A H (by simp [Matrix.det_fin_two, H])
  simp_rw [he] at hc
  exact hc

theorem homogeneous_zero {F : Mat → ℝ} {p : ℝ} (hp : 0 < p) (h : Homogeneous p F) :
    F 0 = 0 := by
  have hh := h 2 (by norm_num) 0
  rw [smul_zero] at hh
  have ht := Real.one_lt_rpow (show (1 : ℝ) < 2 by norm_num) hp
  exact (mul_eq_zero.mp (show (2^p - 1) * F 0 = 0 by linarith)).resolve_left
    (sub_pos.mpr ht).ne'

theorem signed_isotropy {F : Mat → ℝ} (hi : Isotropic F) (A : Mat) :
    F A = F !![s A + t A, 0; 0, s A - t A] := by
  obtain ⟨U, V, hu, hv, h⟩ := signed_rotation A
  rw [← h, hi U V hu hv]

theorem profile_rep {F : Mat → ℝ} {p : ℝ} (hp : 0 < p) (hi : Isotropic F)
    (hh : Homogeneous p F) (A : Mat) :
    F A = (s A + t A) ^ p * profile F ((s A - t A) / (s A + t A)) := by
  have hs : 0 ≤ s A := by unfold s; positivity
  have ht : 0 ≤ t A := by unfold t; positivity
  rw [signed_isotropy hi A]
  rcases (add_nonneg hs ht).eq_or_lt with h | h
  · have hs' : s A = 0 := by linarith
    have ht' : t A = 0 := by linarith
    have z : (!![0, 0; 0, 0] : Mat) = 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp [hs', ht', z, homogeneous_zero hp hh, Real.zero_rpow hp.ne']
  · unfold profile
    rw [← hh _ h]
    congr 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mul_div_cancel₀ _ h.ne']

end Paper1
