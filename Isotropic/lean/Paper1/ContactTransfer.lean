import Paper1.ContactDefs

/-! Transport a normalized minorant by an output reflection or by scaling. -/

noncomputable section
open Set
open scoped Matrix.Norms.Frobenius
namespace Paper1

theorem profile_mirror (F : Mat → ℝ) (z : ℝ) : profile (mirror F) z = profile F (-z) := by
  unfold profile mirror
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, reflection, Fin.sum_univ_two]

theorem PcContact.reflect {F : Mat → ℝ} {z : ℝ} (h : PcContact (mirror F) (-z)) :
    PcContact F z := by
  obtain ⟨G, hc, hl, he⟩ := h
  let T (x : Mat × ℝ) := (reflection * x.1, -x.2)
  have heq (A : Mat) : T (A, A.det) = (reflection * A, (reflection * A).det) := by
    simp [T, Matrix.det_mul, reflection_det]
  have hmir (A : Mat) : mirror F (reflection * A) = F A := by
    simp [mirror, ← mul_assoc, reflection_sq]
  refine ⟨G ∘ T, ⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    have hT : T (a • x + b • y) = a • T x + b • T y := by
      ext <;> simp [T, mul_add, smul_eq_mul]
      ring
    simp only [Function.comp_apply, hT]
    exact hc.2 (mem_univ _) (mem_univ _) ha hb hab
  · intro A
    rw [Function.comp_apply, heq]
    exact (hl _).trans_eq (hmir A)
  · intro A hu hv
    rw [Function.comp_apply, heq]
    exact (he _ (by rw [s_reflect, t_reflect]; linarith)
      (by rw [s_reflect, t_reflect]; linarith)).trans (hmir A)

theorem QcContact.reflect {F : Mat → ℝ} {z : ℝ} (h : QcContact (mirror F) (-z)) :
    QcContact F z := by
  obtain ⟨G, hc, hq, hl, he⟩ := h
  have hmir (A : Mat) : mirror F (reflection * A) = F A := by
    simp [mirror, ← mul_assoc, reflection_sq]
  have hm : Continuous (fun A : Mat ↦ reflection * A) := continuous_const.mul continuous_id
  refine ⟨mirror G, hc.comp hm, qc_left hq reflection, fun A ↦ (hl _).trans_eq (hmir A), ?_⟩
  intro A hu hv
  exact (he _ (by rw [s_reflect, t_reflect]; linarith)
    (by rw [s_reflect, t_reflect]; linarith)).trans (hmir A)

private theorem half_scale {r : ℝ} (hr : 0 ≤ r) (x y : ℝ) :
    Real.sqrt ((r * x)^2 + (r * y)^2) / 2 = r * (Real.sqrt (x^2 + y^2) / 2) := by
  rw [show (r * x)^2 + (r * y)^2 = r^2 * (x^2 + y^2) by ring,
    Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr]
  ring

theorem normalize_moduli (A : Mat) (h : A ∈ interiorMatrices) :
    let r := (s A + t A)⁻¹
    0 < r ∧ s (r • A) + t (r • A) = 1 ∧ s (r • A) - t (r • A) =
      (s A - t A) / (s A + t A) ∧ |(s A - t A) / (s A + t A)| < 1 := by
  change |s A - t A| < s A + t A at h
  have hp := (abs_nonneg _).trans_lt h
  let r := (s A + t A)⁻¹
  have hr : 0 < r := inv_pos.mpr hp
  have hs : s (r • A) = r * s A := by
    simp only [s, Matrix.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub]
    exact half_scale hr.le _ _
  have ht : t (r • A) = r * t A := by
    simp only [t, Matrix.smul_apply, smul_eq_mul, ← mul_add, ← mul_sub]
    exact half_scale hr.le _ _
  refine ⟨hr, ?_, ?_, ?_⟩
  · rw [hs, ht, ← mul_add, inv_mul_cancel₀ hp.ne']
  · rw [hs, ht, ← mul_sub, div_eq_inv_mul]
  · rwa [abs_div, abs_of_pos hp, div_lt_one hp]

theorem PcContact.rescale {p : ℝ} {F : Mat → ℝ} (hh : Homogeneous p F)
    (A : Mat) (h : A ∈ interiorMatrices)
    (hs : PcContact F ((s A - t A) / (s A + t A))) :
    ∃ G : Mat × ℝ → ℝ, ConvexOn ℝ univ G ∧ (∀ B : Mat, G (B, B.det) ≤ F B) ∧
      G (A, A.det) = F A := by
  let r := (s A + t A)⁻¹
  obtain ⟨hr, hu, hv, _⟩ := normalize_moduli A h
  obtain ⟨G, hc, hl, he⟩ := hs
  have hp : 0 < r ^ p := Real.rpow_pos_of_pos hr _
  let T (x : Mat × ℝ) := (r • x.1, r^2 * x.2)
  have heq (B : Mat) : T (B, B.det) = (r • B, (r • B).det) := by simp [T]
  refine ⟨fun x ↦ (r ^ p)⁻¹ * G (T x), ⟨convex_univ, ?_⟩, ?_, ?_⟩
  · intro x _ y _ a b ha hb hab
    have hT : T (a • x + b • y) = a • T x + b • T y := by
      apply Prod.ext
      · change r • (a • x.1 + b • y.1) = a • r • x.1 + b • r • y.1
        rw [smul_add, smul_comm r a, smul_comm r b]
      · change r^2 * (a * x.2 + b * y.2) = a * (r^2 * x.2) + b * (r^2 * y.2)
        ring
    simp only [hT]
    exact (hc.smul (inv_pos.mpr hp).le).2 (mem_univ _) (mem_univ _) ha hb hab
  · intro B
    dsimp only
    rw [heq, inv_mul_le_iff₀ hp, ← hh r hr]
    exact hl _
  · dsimp only
    rw [heq, he (r • A) hu hv, hh r hr, inv_mul_cancel_left₀ hp.ne']

theorem QcContact.rescale {p : ℝ} {F : Mat → ℝ} (hh : Homogeneous p F)
    (A : Mat) (h : A ∈ interiorMatrices)
    (hs : QcContact F ((s A - t A) / (s A + t A))) :
    ∃ G : Mat → ℝ, Continuous G ∧ MorreyQC G ∧ (∀ B : Mat, G B ≤ F B) ∧ G A = F A := by
  let r := (s A + t A)⁻¹
  obtain ⟨hr, hu, hv, _⟩ := normalize_moduli A h
  obtain ⟨G, hc, hq, hl, he⟩ := hs
  have hp : 0 < r ^ p := Real.rpow_pos_of_pos hr _
  have hT : Continuous (fun B : Mat ↦ r • B) :=
    (continuous_id : Continuous (id : Mat → Mat)).const_smul r
  refine ⟨fun B ↦ (r ^ p)⁻¹ * G (r • B), continuous_const.mul (hc.comp hT),
    qc_scale hq (inv_pos.mpr hp).le r, ?_, ?_⟩
  · intro B
    rw [inv_mul_le_iff₀ hp, ← hh r hr]
    exact hl _
  · dsimp only
    rw [he (r • A) hu hv, hh r hr, inv_mul_cancel_left₀ hp.ne']

end Paper1
