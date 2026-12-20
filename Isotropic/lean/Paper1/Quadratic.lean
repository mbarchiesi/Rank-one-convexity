import Paper1.Profile
import Paper1.Moduli
import Paper1.Shear

/-! A finite convex representative in the quadratic case by monotone perspective. -/

noncomputable section
namespace Paper1

private theorem perspective_id (g : ℝ → ℝ) (u v : ℝ) :
    perspective g (u^2) (u*v) = u^2 * g (v/u) := by
  by_cases hu : u = 0
  · simp [hu, perspective]
  · unfold perspective
    rw [show (u*v)/u^2 = v/u by field_simp]

private theorem perspective_sqrt (g : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) (d : ℝ) :
    (Real.sqrt x)^2 * g (d / Real.sqrt x / Real.sqrt x) = perspective g x d := by
  rw [← div_mul_eq_div_div, ← sq, Real.sq_sqrt hx]
  rfl

theorem quadratic : TargetQuadratic := by
  intro p F _ _ hi hh roc hp
  subst p
  have rep (A : Mat) :
      F A = (s A + t A)^2 * profile F ((s A - t A) / (s A + t A)) := by
    simpa only [Real.rpow_two] using profile_rep (by norm_num : (0 : ℝ) < 2) hi hh A
  apply poly_of_perspective (profile_convex roc) u_sq_convex det_le_u_sq
  · intro A
    rw [← det_moduli A, perspective_id, ← rep A]
  · intro d x y hd hxy
    have hx := (abs_nonneg d).trans hd
    have h := shear_monotone
      (W := fun u v ↦ u^2 * profile F (v / u)) roc rep hd hxy
    simpa only [perspective_sqrt _ hx, perspective_sqrt _ (hx.trans hxy)] using h

end Paper1
