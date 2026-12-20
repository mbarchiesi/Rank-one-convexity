import Paper1.Statements

/-!
Basic geometry and the growth argument for Theorem 1.2.
The final perspective criterion also applies to signed profiles.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Frobenius
namespace Paper1

theorem volume_cell : volume (Icc (0 : Plane) 1) = 1 := by
  simp [Real.volume_Icc_pi]

theorem qc_const (c : ℝ) : MorreyQC (fun _ ↦ c) := by
  intro _ _ _ _
  simp [Measure.real, volume_cell]

/-- Algebraic step in the variant of Proposition 5.1. For increments of the
same sign, prescribe the trace and determinant using a symmetric perturbation
of rank at most one. -/
theorem symmetric_lift {w x y : ℝ} (hw : w < 1) (hx : w ≤ x) (hy : y ≤ 1)
    (hs : 0 ≤ (x - 1) * (y - w)) :
    ∃ H : Mat, H 0 1 = H 1 0 ∧ H.det = 0 ∧
      (1 + H 0 0) + (w + H 1 1) = x + y ∧
      ((!![1, 0; 0, w] : Mat) + H).det = x * y := by
  let a := (x - 1) * (1 - y) / (1 - w)
  let b := (x - w) * (y - w) / (1 - w)
  have hc : 0 ≤ a * b := by
    have e : a * b = (x - 1) * (y - w) * (1 - y) * (x - w) / (1 - w)^2 := by
      unfold a b
      field_simp
    rw [e]
    exact div_nonneg (mul_nonneg (mul_nonneg hs (sub_nonneg.mpr hy)) (sub_nonneg.mpr hx))
      (sq_nonneg _)
  have ha : a + b = x + y - (1 + w) := by
    unfold a b
    field_simp
    ring
  have hb : b + w * a = x * y - w := by
    unfold a b
    field_simp
    ring
  refine ⟨!![a, Real.sqrt (a*b); Real.sqrt (a*b), b], rfl, ?_, ?_, ?_⟩
  · simp [Matrix.det_fin_two, Real.mul_self_sqrt hc]
  · change 1 + a + (w + b) = x + y
    linarith
  · simp [Matrix.det_fin_two, Real.mul_self_sqrt hc]
    linarith

theorem det_moduli (A : Mat) : (s A + t A) * (s A - t A) = A.det := by
  rw [← sq_sub_sq, s, t, div_pow, div_pow, Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), Matrix.det_fin_two]
  ring

theorem det_midpoint (A H : Mat) :
    (A + H).det + (A - H).det = 2 * (A.det + H.det) := by
  simp only [Matrix.det_fin_two, Matrix.add_apply, Matrix.sub_apply]
  ring

theorem convex_poly {F : Mat → ℝ} (h : ConvexOn ℝ univ F) : Polyconvex F := by
  refine ⟨fun z ↦ F z.1, ⟨convex_univ, ?_⟩, fun _ ↦ rfl⟩
  intro x _ y _ a b ha hb hab
  exact h.2 (mem_univ x.1) (mem_univ y.1) ha hb hab

private theorem minorant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : E → ℝ} (hG : ConvexOn ℝ univ G)
    (x : E) {a : ℝ} (ha : a < G x) :
    ∃ (L : E →ₗ[ℝ] ℝ) (c : ℝ), (∀ y, L y + c ≤ G y) ∧ L x + c = a := by
  obtain ⟨L, c, hL, heq⟩ := hG.exists_affine_le_of_lt (𝕜 := ℝ) (mem_univ x)
    ha isClosed_univ (hG.continuousOn isOpen_univ).lowerSemicontinuousOn
  exact ⟨L.toLinearMap, c, fun y ↦ hL ⟨y, mem_univ y⟩, heq⟩

private theorem scale_bound {p : ℝ} {F : Mat → ℝ} {G : Mat × ℝ → ℝ}
    (hom : Homogeneous p F) (rep : ∀ A : Mat, G (A, A.det) = F A)
    {L : Mat × ℝ →ₗ[ℝ] ℝ} {c : ℝ} (lower : ∀ y, L y + c ≤ G y)
    (A : Mat) (k r : ℝ) (hr : 0 < r) :
    r ^ (1 - k) * L (A, 0) + r ^ (2 - k) * L (0, A.det) + r ^ (0 - k) * c ≤
      r ^ (p - k) * F A := by
  have h := lower (r • A, (r • A).det)
  rw [rep, hom r hr] at h
  have he : (r • A, (r • A).det) = r • (A, (0 : ℝ)) + (r^2) • ((0 : Mat), A.det) := by
    simp [Prod.smul_mk, Prod.mk_add_mk]
  rw [he, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  simp only [Real.rpow_sub hr, Real.rpow_zero, Real.rpow_one, Real.rpow_two]
  convert div_le_div_of_nonneg_right h (Real.rpow_nonneg hr.le k) using 1 <;> ring

private theorem pow_limit {a b : ℝ} (h : a < b) (d : ℝ) :
    Tendsto (fun r : ℝ ↦ r ^ (a - b) * d) atTop (𝓝 0) := by
  simpa only [neg_sub, zero_mul] using
    (tendsto_rpow_neg_atTop (sub_pos.mpr h)).mul_const d

/-- Theorem 1.2(i), necessity. Positive homogeneity and polyconvexity suffice. -/
theorem super_nonneg {p : ℝ} {F : Mat → ℝ} (hp : 2 < p)
    (hom : Homogeneous p F) (poly : Polyconvex F) (A : Mat) : 0 ≤ F A := by
  obtain ⟨G, hG, rep⟩ := poly
  obtain ⟨L, c, lower, _⟩ := minorant hG (A, A.det) (sub_one_lt _)
  have lim := ((pow_limit (show 1 < p by linarith) (L (A, 0))).add
    (pow_limit hp (L (0, A.det)))).add (pow_limit (show 0 < p by linarith) c)
  simp only [zero_add] at lim
  apply le_of_tendsto lim
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  simpa only [sub_self, Real.rpow_zero, one_mul] using scale_bound hom rep lower A p r hr

private theorem det_coeff_zero {p : ℝ} {F : Mat → ℝ} {G : Mat × ℝ → ℝ}
    (hp : p < 2) (hom : Homogeneous p F) (rep : ∀ A : Mat, G (A, A.det) = F A)
    {L : Mat × ℝ →ₗ[ℝ] ℝ} {c : ℝ} (lower : ∀ y, L y + c ≤ G y) (d : ℝ) :
    L (0, d) = 0 := by
  have hn (t : ℝ) : L (0, t) ≤ 0 := by
    let A : Mat := !![1, 0; 0, t]
    have hdet : A.det = t := by simp [A, Matrix.det_fin_two]
    have lim := ((pow_limit (show (1 : ℝ) < 2 by norm_num) (L (A, 0))).add
      (tendsto_const_nhds (x := L (0, t)))).add (pow_limit (show (0 : ℝ) < 2 by norm_num) c)
    simp only [zero_add, add_zero] at lim
    apply le_of_tendsto_of_tendsto lim (pow_limit hp (F A))
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    simpa only [hdet, sub_self, Real.rpow_zero, one_mul] using scale_bound hom rep lower A 2 r hr
  refine le_antisymm (hn d) ?_
  have h := hn (-d)
  rw [show ((0 : Mat), -d) = -((0 : Mat), d) by simp, map_neg] at h
  exact neg_nonpos.mp h

/-- Theorem 1.2(iii) holds without isotropy or rank-one convexity. -/
theorem sub_poly_iff {p : ℝ} {F : Mat → ℝ} (hp : p < 2) (hom : Homogeneous p F) :
    Polyconvex F ↔ ConvexOn ℝ univ F := by
  refine ⟨?_, convex_poly⟩
  rintro ⟨G, hG, rep⟩
  have eq (A : Mat) (d : ℝ) : G (A, d) = F A := by
    rw [← rep]
    have h (x y : ℝ) : G (A, x) ≤ G (A, y) := by
      refine le_of_forall_lt_imp_le_of_dense fun a ha ↦ ?_
      obtain ⟨L, c, lower, contact⟩ := minorant hG (A, x) ha
      have ind (z : ℝ) : L (A, z) = L (A, 0) := by
        have h := map_add L (A, (0 : ℝ)) ((0 : Mat), z)
        simpa [Prod.mk_add_mk, det_coeff_zero hp hom rep lower z] using h
      rw [← contact, ind x, ← ind y]
      exact lower (A, y)
    exact le_antisymm (h _ _) (h _ _)
  refine ⟨convex_univ, ?_⟩
  intro A _ B _ a b ha hb hab
  have h := hG.2 (mem_univ (A, (0 : ℝ))) (mem_univ (B, (0 : ℝ))) ha hb hab
  simpa only [Prod.smul_mk, Prod.mk_add_mk, eq] using h

/-- Perspective on the cone x ≥ |d|. The factor x gives value zero at the vertex. -/
def perspective (g : ℝ → ℝ) (x d : ℝ) : ℝ := x * g (d / x)

private theorem perspective_jensen {g : ℝ → ℝ} (hg : ConvexOn ℝ univ g)
    {x y d e a b : ℝ} (hx : |d| ≤ x) (hy : |e| ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    perspective g (a*x + b*y) (a*d + b*e) ≤
      a * perspective g x d + b * perspective g y e := by
  have recov {z r : ℝ} (hz : |r| ≤ z) : z * (r / z) = r := by
    by_cases h : z = 0
    · subst z
      simp [abs_nonpos_iff.mp hz]
    · field_simp
  have hx' := mul_nonneg ha ((abs_nonneg d).trans hx)
  have hy' := mul_nonneg hb ((abs_nonneg e).trans hy)
  unfold perspective
  rcases (add_nonneg hx' hy').eq_or_lt with h | h
  · rw [← h, ← mul_assoc a, ← mul_assoc b, show a*x = 0 by linarith,
      show b*y = 0 by linarith]
    simp
  let z := a*x + b*y
  have hz : z ≠ 0 := h.ne'
  have sum : a*x/z + b*y/z = 1 := by rw [← add_div, div_self hz]
  have cv := hg.2 (mem_univ (d / x)) (mem_univ (e / y))
    (div_nonneg hx' h.le) (div_nonneg hy' h.le) sum
  simp only [smul_eq_mul] at cv
  have step (i j k : ℝ) : i*j/z*k = i*(j*k)/z := by ring
  rw [step a x, step b y, recov hx, recov hy, ← add_div] at cv
  convert mul_le_mul_of_nonneg_left cv h.le using 1
  change _ = z * (a*x/z*g (d/x) + b*y/z*g (e/y))
  field_simp

/-- Criterion for Theorem 1.2(ii). The theorem `quadratic` in Paper1/Quadratic.lean
checks these hypotheses for X(A) = u(A)^2 and the profile in the paper. -/
theorem poly_of_perspective {F X : Mat → ℝ} {g : ℝ → ℝ}
    (hg : ConvexOn ℝ univ g) (hX : ConvexOn ℝ univ X)
    (bound : ∀ A : Mat, |A.det| ≤ X A)
    (rep : ∀ A : Mat, perspective g (X A) A.det = F A)
    (mono : ∀ d x y : ℝ, |d| ≤ x → x ≤ y → perspective g x d ≤ perspective g y d) :
    Polyconvex F := by
  let Z (z : Mat × ℝ) := max (X z.1) |z.2|
  refine ⟨fun z ↦ perspective g (Z z) z.2, ⟨convex_univ, ?_⟩, ?_⟩
  · intro v _ w _ a b ha hb hab
    have bd (z : Mat × ℝ) : |z.2| ≤ Z z := le_max_right _ _
    have est : Z (a • v + b • w) ≤ a * Z v + b * Z w := by
      refine max_le ?_ ?_
      · exact (hX.2 (mem_univ v.1) (mem_univ w.1) ha hb hab).trans
          (add_le_add (mul_le_mul_of_nonneg_left (le_max_left _ _) ha)
            (mul_le_mul_of_nonneg_left (le_max_left _ _) hb))
      · change |a*v.2 + b*w.2| ≤ _
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        exact add_le_add (mul_le_mul_of_nonneg_left (bd v) ha)
          (mul_le_mul_of_nonneg_left (bd w) hb)
    exact (mono _ _ _ (bd _) est).trans (perspective_jensen hg (bd v) (bd w) ha hb)
  · intro A
    simpa [Z, max_eq_left (bound A)] using rep A

theorem super_nec : TargetSuperNec := by
  intro p F _ _ _ hom _ hp poly A
  exact super_nonneg hp hom poly A

theorem sub_nec : TargetSubNec := by
  intro p F _ _ _ hom _ hp poly
  exact (sub_poly_iff hp hom).mp poly

theorem sub_suff : TargetSubSuff := by
  intro p F _ _ _ _ _ _ h
  exact convex_poly h

end Paper1
