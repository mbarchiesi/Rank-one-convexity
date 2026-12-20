import Paper1.Core
import Paper1.Tangent
import Paper1.LocalGrowth
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! Use symmetric_lift. On the symmetric segment 2s equals the nonnegative trace,
and the determinant is affine. At the endpoint use u+v=x+y, uv=xy and u≥v.
For differentiability at zero use the two sqrt formulas directly. Both
arguments are positive because -1 < w < 1. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

private theorem differentiable_half_length {f g : ℝ → ℝ}
    (hf : DifferentiableAt ℝ f 0) (hg : DifferentiableAt ℝ g 0) (h0 : f 0 ≠ 0) :
    DifferentiableAt ℝ (fun r ↦ Real.sqrt ((f r)^2 + (g r)^2) / 2) 0 :=
  (((hf.pow 2).add (hg.pow 2)).sqrt
    (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h0) (sq_nonneg _)))).div_const 2

theorem spectral_path {w x y : ℝ} (hw : -1 < w) (hw' : w < 1)
    (hx : w < x) (hy : y < 1) (hxy : |y| ≤ x) (hs : 0 < (x - 1) * (y - w)) :
    ∃ H : Mat, H.det = 0 ∧ H ≠ 0 ∧
      let M (r : ℝ) := (!![1, 0; 0, w] : Mat) + r • H
      let X (r : ℝ) := s (M r) + t (M r)
      let Y (r : ℝ) := s (M r) - t (M r)
      X 0 = 1 ∧ Y 0 = w ∧ X 1 = x ∧ Y 1 = y ∧
      DifferentiableAt ℝ X 0 ∧ DifferentiableAt ℝ Y 0 ∧
      ∀ r ∈ Icc (0 : ℝ) 1, X r + Y r = 1 + w + r * (x + y - (1 + w)) ∧
        X r * Y r = w + r * (x * y - w) := by
  obtain ⟨H, hsym, hdet, htrace, hend⟩ := symmetric_lift hw' hx.le hy.le hs.le
  let M (r : ℝ) := (!![1, 0; 0, w] : Mat) + r • H
  let X (r : ℝ) := s (M r) + t (M r)
  let Y (r : ℝ) := s (M r) - t (M r)
  have h00 (r : ℝ) : M r 0 0 = 1 + r * H 0 0 := by simp [M, smul_eq_mul]
  have h11 (r : ℝ) : M r 1 1 = w + r * H 1 1 := by simp [M, smul_eq_mul]
  have h01 (r : ℝ) : M r 0 1 = r * H 0 1 := by simp [M, smul_eq_mul]
  have h10 (r : ℝ) : M r 1 0 = r * H 1 0 := by simp [M, smul_eq_mul]
  have htraceM (r : ℝ) : M r 0 0 + M r 1 1 = 1 + w + r * (x + y - (1 + w)) := by
    have hcoef : H 0 0 + H 1 1 = x + y - (1 + w) := by linarith only [htrace]
    rw [h00, h11, ← hcoef]
    ring
  have hsum (r : ℝ) (hr : r ∈ Icc (0 : ℝ) 1) :
      X r + Y r = 1 + w + r * (x + y - (1 + w)) := by
    have hxy' : 0 ≤ x + y := by linarith only [(abs_le.mp hxy).1]
    have hn : 0 ≤ M r 0 0 + M r 1 1 := calc
      0 ≤ (1 - r) * (1 + w) + r * (x + y) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hr.2) (by linarith)) (mul_nonneg hr.1 hxy')
      _ = M r 0 0 + M r 1 1 := by rw [htraceM]; ring
    have hoff : M r 1 0 - M r 0 1 = 0 := by rw [h10, h01, hsym, sub_self]
    have hsv : s (M r) = (M r 0 0 + M r 1 1) / 2 := by
      unfold s
      rw [hoff, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, Real.sqrt_sq hn]
    dsimp only [X, Y]
    rw [hsv]
    linarith only [htraceM r]
  have hdetM (r : ℝ) :
      (M r).det = w + r * (H 1 1 + w * H 0 0) + r^2 * H.det := by
    simp only [Matrix.det_fin_two, h00, h11, h01, h10]
    ring
  have hdet1 : (M 1).det = x * y := by simpa [M] using hend
  have hdetCoeff : H 1 1 + w * H 0 0 = x * y - w := by
    have h := hdetM 1
    rw [hdet1, hdet] at h
    linarith only [h]
  have hprod (r : ℝ) : X r * Y r = w + r * (x * y - w) := by
    dsimp only [X, Y]
    rw [det_moduli, hdetM, hdet, hdetCoeff, mul_zero, add_zero]
  have hsum0 : X 0 + Y 0 = 1 + w := by
    simpa only [zero_mul, add_zero] using hsum 0 ⟨le_rfl, zero_le_one⟩
  have ht0 : t (M 0) = (1 - w) / 2 := by
    unfold t
    simp only [h00, h11, h01, h10, zero_mul, add_zero,
      zero_pow (by decide : (2 : ℕ) ≠ 0)]
    rw [Real.sqrt_sq (sub_nonneg.mpr hw'.le)]
  have hdiff0 : X 0 - Y 0 = 1 - w := by
    dsimp only [X, Y]
    linarith only [ht0]
  have hX0 : X 0 = 1 := by linarith only [hsum0, hdiff0]
  have hY0 : Y 0 = w := by linarith only [hsum0, hdiff0]
  have hsum1 : X 1 + Y 1 = x + y := by linarith only [hsum 1 ⟨zero_le_one, le_rfl⟩]
  have hprod1 : X 1 * Y 1 = x * y := by linarith only [hprod 1]
  have hsq : (X 1 - Y 1)^2 = (x - y)^2 := calc
    _ = (X 1 + Y 1)^2 - 4 * (X 1 * Y 1) := by ring
    _ = _ := by rw [hsum1, hprod1]; ring
  have hn1 : 0 ≤ X 1 - Y 1 := by
    have ht : 0 ≤ t (M 1) := by unfold t; positivity
    dsimp only [X, Y]
    linarith only [ht]
  have hdiff1 : X 1 - Y 1 = x - y :=
    (pow_left_inj₀ hn1 (sub_nonneg.mpr (abs_le.mp hxy).2) (by decide : (2 : ℕ) ≠ 0)).mp hsq
  have hX1 : X 1 = x := by linarith only [hsum1, hdiff1]
  have hY1 : Y 1 = y := by linarith only [hsum1, hdiff1]
  have hne : H ≠ 0 := by
    intro hz
    have hM : M 1 = M 0 := by simp [M, hz]
    have hY : Y 1 = Y 0 := by dsimp only [Y]; rw [hM]
    rw [hY1, hY0] at hY
    rw [hY, sub_self, mul_zero] at hs
    exact (lt_irrefl 0) hs
  have hd (i j : Fin 2) : DifferentiableAt ℝ (fun r ↦ M r i j) 0 := by
    change DifferentiableAt ℝ (fun r : ℝ ↦ (!![1, 0; 0, w] : Mat) i j + r * H i j) 0
    fun_prop
  have hds : DifferentiableAt ℝ (fun r ↦ s (M r)) 0 := by
    unfold s
    apply differentiable_half_length ((hd 0 0).add (hd 1 1)) ((hd 1 0).sub (hd 0 1))
    change M 0 0 0 + M 0 1 1 ≠ 0
    simp only [h00, h11, zero_mul, add_zero]
    exact ne_of_gt (by linarith)
  have hdt : DifferentiableAt ℝ (fun r ↦ t (M r)) 0 := by
    unfold t
    apply differentiable_half_length ((hd 0 0).sub (hd 1 1)) ((hd 1 0).add (hd 0 1))
    change M 0 0 0 - M 0 1 1 ≠ 0
    simp only [h00, h11, zero_mul, add_zero]
    exact ne_of_gt (by linarith)
  exact ⟨H, hdet, hne, hX0, hY0, hX1, hY1, hds.add hdt, hds.sub hdt,
    fun r hr ↦ ⟨hsum r hr, hprod r⟩⟩

end Paper1
