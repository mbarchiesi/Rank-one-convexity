import Paper1.Core

/-! Convex minorants on the determinant graph produce a finite representative.
No sign, isotropy or continuity assumption is needed in this step of §3.4. -/

noncomputable section
open Set
namespace Paper1

private theorem graph_midpoint (z : Mat × ℝ) :
    ∃ B C : Mat, (1/2 : ℝ) • (B, B.det) + (1/2 : ℝ) • (C, C.det) = z := by
  obtain ⟨A, d⟩ := z
  let H : Mat := !![1, 0; 0, d - A.det]
  have hdet : H.det = d - A.det := by simp [H, Matrix.det_fin_two]
  refine ⟨A + H, A - H, ?_⟩
  apply Prod.ext
  · change (1/2 : ℝ) • (A + H) + (1/2 : ℝ) • (A - H) = A
    rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ,
      smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  · change 1/2 * (A + H).det + 1/2 * (A - H).det = d
    rw [← mul_add, det_midpoint, hdet]
    ring

theorem poly_of_supports {F : Mat → ℝ}
    (support : ∀ A : Mat, ∃ G : Mat × ℝ → ℝ,
      ConvexOn ℝ univ G ∧ (∀ B : Mat, G (B, B.det) ≤ F B) ∧ G (A, A.det) = F A) :
    Polyconvex F := by
  choose G cv low touch using support
  have bounded (z : Mat × ℝ) : BddAbove (range fun i ↦ G i z) := by
    obtain ⟨B, C, hz⟩ := graph_midpoint z
    refine ⟨(1/2) * F B + (1/2) * F C, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← hz]
    exact ((cv i).2 (mem_univ _) (mem_univ _) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (low i B) (by norm_num))
        (mul_le_mul_of_nonneg_left (low i C) (by norm_num)))
  refine ⟨fun z ↦ ⨆ i, G i z, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    refine ciSup_le fun i ↦ ?_
    exact ((cv i).2 (mem_univ x) (mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (bounded x) i) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (bounded y) i) hb))
  · intro A
    exact le_antisymm (ciSup_le fun i ↦ low i A)
      ((touch A).symm.le.trans (le_ciSup (bounded (A, A.det)) A))

end Paper1
