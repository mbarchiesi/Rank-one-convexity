import Paper1.Envelope
import Paper1.Blocks
import Mathlib.Analysis.Convex.Continuous

/-! Adapt poly_of_supports in Envelope to a dense set of contacts.
Use an indexed family on the subtype D, nonempty by density. Bound the
supremum using determinant graph midpoints. Then the convex representative
is continuous on the whole space and equality extends by density. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

private theorem dense_graph_midpoint (z : Mat × ℝ) :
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

theorem poly_dense {D : Set Mat} (hd : Dense D) {F : Mat → ℝ} (hc : Continuous F)
    (hs : ∀ A ∈ D, ∃ G : Mat × ℝ → ℝ, ConvexOn ℝ univ G ∧
      (∀ B : Mat, G (B, B.det) ≤ F B) ∧ G (A, A.det) = F A) : Polyconvex F := by
  let : Nonempty D := by
    obtain ⟨A, hA⟩ := hd.nonempty
    exact ⟨⟨A, hA⟩⟩
  have support (A : D) : ∃ G : Mat × ℝ → ℝ, ConvexOn ℝ univ G ∧
      (∀ B : Mat, G (B, B.det) ≤ F B) ∧ G (A.val, A.val.det) = F A.val :=
    hs A.val A.property
  choose G cv low touch using support
  have bounded (z : Mat × ℝ) : BddAbove (range fun i ↦ G i z) := by
    obtain ⟨B, C, hz⟩ := dense_graph_midpoint z
    refine ⟨(1/2) * F B + (1/2) * F C, ?_⟩
    rintro _ ⟨i, rfl⟩
    rw [← hz]
    exact ((cv i).2 (mem_univ _) (mem_univ _) (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).trans
      (add_le_add (mul_le_mul_of_nonneg_left (low i B) (by norm_num))
        (mul_le_mul_of_nonneg_left (low i C) (by norm_num)))
  let E : Mat × ℝ → ℝ := fun z ↦ ⨆ i : D, G i z
  have hE : ConvexOn ℝ univ E := by
    refine ⟨convex_univ, ?_⟩
    intro x _ y _ a b ha hb hab
    dsimp only [E]
    refine ciSup_le fun i ↦ ?_
    exact ((cv i).2 (mem_univ x) (mem_univ y) ha hb hab).trans
      (add_le_add (mul_le_mul_of_nonneg_left (le_ciSup (bounded x) i) ha)
        (mul_le_mul_of_nonneg_left (le_ciSup (bounded y) i) hb))
  have hEcont : Continuous E := continuousOn_univ.mp (hE.continuousOn isOpen_univ)
  have hgraph : Continuous (fun A : Mat ↦ (A, A.det)) :=
    continuous_id.prodMk continuous_id.matrix_det
  have heq : EqOn (fun A : Mat ↦ E (A, A.det)) F D := by
    intro A hA
    exact le_antisymm (ciSup_le fun i ↦ low i A)
      ((touch ⟨A, hA⟩).symm.le.trans (le_ciSup (bounded (A, A.det)) ⟨A, hA⟩))
  have hext := Continuous.ext_on hd (hEcont.comp hgraph) hc heq
  exact ⟨E, hE, fun A ↦ congrFun hext A⟩

end Paper1
