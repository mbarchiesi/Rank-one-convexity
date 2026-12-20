import Paper1.Statements

/-! Determinant-preserving monotonicity on the cone of signed singular values.
The hypothesis is the reduction of F to a function W of (u,v). Show monotonicity
by evenness and convexity on shear lines as in (2.2). For determinant d and
positive singular value u, take h = u - |d| / u. Include the origin. -/

noncomputable section
open Set
namespace Paper1

private def shearDirection : Mat := !![0, 1; 0, 0]

private def shearAt (r q h : ℝ) : Mat :=
  (!![r, 0; 0, q] : Mat) + h • shearDirection

private theorem shear_moduli (r q h : ℝ) :
    s (shearAt r q h) = Real.sqrt ((r + q)^2 + h^2) / 2 ∧
    t (shearAt r q h) = Real.sqrt ((r - q)^2 + h^2) / 2 := by
  constructor <;>
    simp [s, t, shearAt, shearDirection, Matrix.add_apply, smul_eq_mul]

private def shearHeight (d z : ℝ) : ℝ :=
  Real.sqrt z - |d| / Real.sqrt z

private theorem sqrt_mul_abs_div {d z : ℝ} (hz : |d| ≤ z) :
    Real.sqrt z * (|d| / Real.sqrt z) = |d| := by
  by_cases hu : Real.sqrt z = 0
  · have hz₀ : z = 0 := by
      simpa [hu] using (Real.sq_sqrt ((abs_nonneg d).trans hz)).symm
    have hd₀ : |d| = 0 := le_antisymm (hz.trans_eq hz₀) (abs_nonneg d)
    simp [hd₀]
  · field_simp

private theorem abs_div_sqrt_le_sqrt {d z : ℝ} (hz : |d| ≤ z) :
    |d| / Real.sqrt z ≤ Real.sqrt z := by
  by_cases hu : Real.sqrt z = 0
  · simp [hu]
  · rw [div_le_iff₀ (lt_of_le_of_ne (Real.sqrt_nonneg z) (Ne.symm hu)),
      Real.mul_self_sqrt ((abs_nonneg d).trans hz)]
    exact hz

private theorem shear_height_mono {d x y : ℝ} (hx : |d| ≤ x) (hxy : x ≤ y) :
    shearHeight d x ≤ shearHeight d y := by
  have hsqrt := Real.sqrt_le_sqrt hxy
  have hdiv : |d| / Real.sqrt y ≤ |d| / Real.sqrt x := by
    by_cases hu : Real.sqrt x = 0
    · have hzero : |d| = 0 := by simpa [hu] using (sqrt_mul_abs_div hx).symm
      simp [hzero]
    · exact div_le_div_of_nonneg_left (abs_nonneg d)
        (lt_of_le_of_ne (Real.sqrt_nonneg x) (Ne.symm hu)) hsqrt
  exact sub_le_sub hsqrt hdiv

private theorem shear_height_moduli {d z : ℝ} (hz : |d| ≤ z) :
    let r := Real.sqrt |d|
    let q := if 0 ≤ d then r else -r
    let A := shearAt r q (shearHeight d z)
    s A = (Real.sqrt z + d / Real.sqrt z) / 2 ∧
    t A = (Real.sqrt z - d / Real.sqrt z) / 2 := by
  let r := Real.sqrt |d|
  let u := Real.sqrt z
  let v := |d| / u
  have hv : 0 ≤ v := div_nonneg (abs_nonneg d) (Real.sqrt_nonneg z)
  have hvu : v ≤ u := abs_div_sqrt_le_sqrt hz
  have huv : u * v = |d| := sqrt_mul_abs_div hz
  have hr : r ^ 2 = |d| := Real.sq_sqrt (abs_nonneg d)
  have hsum : Real.sqrt ((r + r)^2 + (u - v)^2) = u + v := by
    rw [show (r + r)^2 + (u - v)^2 = (u + v)^2 by nlinarith only [hr, huv]]
    exact Real.sqrt_sq ((Real.sqrt_nonneg z).trans (le_add_of_nonneg_right hv))
  have hsub : Real.sqrt ((u - v)^2) = u - v := Real.sqrt_sq (sub_nonneg.mpr hvu)
  change s (shearAt r (if 0 ≤ d then r else -r) (u - v)) = (u + d / u) / 2 ∧
    t (shearAt r (if 0 ≤ d then r else -r) (u - v)) = (u - d / u) / 2
  by_cases hd : 0 ≤ d
  · have hvd : d / u = v := by simp [v, abs_of_nonneg hd]
    obtain ⟨hs, ht⟩ := shear_moduli r r (u - v)
    rw [ite_eq_left hd, hs, ht, hvd, hsum]
    simp [hsub]
  · have hvd : d / u = -v := by simp [v, abs_of_neg (lt_of_not_ge hd), neg_div]
    obtain ⟨hs, ht⟩ := shear_moduli r (-r) (u - v)
    rw [ite_eq_right hd, hs, ht, hvd]
    simp [hsub, hsum, sub_neg_eq_add, ← sub_eq_add_neg]

private theorem even_convex_le {f : ℝ → ℝ} (hf : ConvexOn ℝ univ f)
    (he : ∀ a, f (-a) = f a) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    f a ≤ f b := by
  rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
  · have ha₀ : a = b := le_antisymm hab (hb ▸ ha)
    rw [ha₀]
  · let leftWeight := (b + a) / (2 * b)
    let rightWeight := (b - a) / (2 * b)
    have hden : 0 < 2 * b := mul_pos (by norm_num) hb
    have h₁ : 0 ≤ leftWeight := div_nonneg (add_nonneg hb.le ha) hden.le
    have h₂ : 0 ≤ rightWeight := div_nonneg (sub_nonneg.mpr hab) hden.le
    have hsum : leftWeight + rightWeight = 1 := by
      dsimp [leftWeight, rightWeight]
      field_simp
      ring
    have hcomb : leftWeight * b + rightWeight * (-b) = a := by
      dsimp [leftWeight, rightWeight]
      field_simp
      ring
    have h := hf.2 (mem_univ b) (mem_univ (-b)) h₁ h₂ hsum
    rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hcomb, he,
      ← add_mul, hsum, one_mul] at h
    exact h

theorem shear_monotone {F : Mat → ℝ} {W : ℝ → ℝ → ℝ}
    (roc : RankOneConvex F) (rep : ∀ A : Mat, F A = W (s A + t A) (s A - t A))
    {d x y : ℝ} (hd : |d| ≤ x) (hxy : x ≤ y) :
    W (Real.sqrt x) (d / Real.sqrt x) ≤ W (Real.sqrt y) (d / Real.sqrt y) := by
  let r := Real.sqrt |d|
  let q := if 0 ≤ d then r else -r
  let f := fun h ↦ F (shearAt r q h)
  have hdet : shearDirection.det = 0 := by simp [shearDirection, Matrix.det_fin_two_of]
  have hconv : ConvexOn ℝ univ f := roc (!![r, 0; 0, q]) shearDirection hdet
  have heven (h : ℝ) : f (-h) = f h := by
    obtain ⟨hs, ht⟩ := shear_moduli r q h
    obtain ⟨hs', ht'⟩ := shear_moduli r q (-h)
    dsimp [f]
    rw [rep, rep, hs, ht, hs', ht', neg_sq]
  have hrep {z : ℝ} (hz : |d| ≤ z) :
      f (shearHeight d z) = W (Real.sqrt z) (d / Real.sqrt z) := by
    obtain ⟨hs, ht⟩ := shear_height_moduli hz
    dsimp [f]
    rw [rep, hs, ht]
    congr 1 <;> ring
  rw [← hrep hd, ← hrep (hd.trans hxy)]
  exact even_convex_le hconv heven (sub_nonneg.mpr (abs_div_sqrt_le_sqrt hd))
    (shear_height_mono hd hxy)

end Paper1
