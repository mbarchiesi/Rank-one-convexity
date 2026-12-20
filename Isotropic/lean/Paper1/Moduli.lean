import Paper1.Statements
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex

/-! Nonnegative convex moduli and squared maximal signed singular value.
Use the triangle inequality for two explicit Euclidean lengths, or prove its
two-variable form by the determinant-square identity and Cauchy–Schwarz. -/

noncomputable section
open Set
namespace Paper1

private theorem convex_half_length (x y : Mat →ₗ[ℝ] ℝ) :
    ConvexOn ℝ univ (fun A ↦ Real.sqrt ((x A)^2 + (y A)^2) / 2) := by
  let L : Mat →ₗ[ℝ] ℂ :=
    { toFun := fun A ↦ ⟨x A, y A⟩
      map_add' := by
        intro A B
        apply Complex.ext <;> simp
      map_smul' := by
        intro r A
        apply Complex.ext <;> simp }
  have h : ConvexOn ℝ univ (fun A ↦ ‖L A‖) := by
    simpa only [preimage_univ, Function.comp_apply] using! convexOn_univ_norm.comp_linearMap L
  simpa only [smul_eq_mul, ← div_eq_inv_mul, Complex.norm_eq_sqrt_sq_add_sq, L] using!
    h.smul (c := (2 : ℝ)⁻¹) (by positivity)

theorem s_convex : ConvexOn ℝ univ s := by
  let e := Matrix.entryLinearMap (m := Fin 2) (n := Fin 2) ℝ ℝ
  exact convex_half_length (e 0 0 + e 1 1) (e 1 0 - e 0 1)

theorem t_convex : ConvexOn ℝ univ t := by
  let e := Matrix.entryLinearMap (m := Fin 2) (n := Fin 2) ℝ ℝ
  exact convex_half_length (e 0 0 - e 1 1) (e 1 0 + e 0 1)

theorem u_sq_convex : ConvexOn ℝ univ (fun A : Mat ↦ (s A + t A)^2) := by
  exact (s_convex.add t_convex).pow (fun A _ ↦ by
    change 0 ≤ s A + t A
    unfold s t
    positivity) 2

private theorem det_moduli (A : Mat) : (s A + t A) * (s A - t A) = A.det := by
  rw [← sq_sub_sq, s, t, div_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Matrix.det_fin_two]
  ring

theorem det_le_u_sq (A : Mat) : |A.det| ≤ (s A + t A)^2 := by
  have hs : 0 ≤ s A := by unfold s; positivity
  have ht : 0 ≤ t A := by unfold t; positivity
  have hu : 0 ≤ s A + t A := add_nonneg hs ht
  rw [← det_moduli A, abs_mul, abs_of_nonneg hu, pow_two]
  exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, by linarith⟩) hu

end Paper1
