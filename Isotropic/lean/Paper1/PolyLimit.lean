import Paper1.Envelope
import Paper1.Blocks
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Topology.Order.LiminfLimsup

/-! For nonnegative functions, polyconvexity is closed under pointwise limits.
Replace each representative by its maximum with zero. Every point of the
lifted space is the midpoint of two points of the determinant graph, as
in Envelope, so each scalar sequence is bounded. Its limsup is convex by
the eventual upper bounds and agrees with F on the graph. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

private theorem limit_graph_midpoint (z : Mat × ℝ) :
    ∃ B C : Mat, (1 / 2 : ℝ) • (B, B.det) + (1 / 2 : ℝ) • (C, C.det) = z := by
  obtain ⟨A, d⟩ := z
  let H : Mat := !![1, 0; 0, d - A.det]
  have hdet : H.det = d - A.det := by simp [H, Matrix.det_fin_two]
  refine ⟨A + H, A - H, ?_⟩
  apply Prod.ext
  · change (1 / 2 : ℝ) • (A + H) + (1 / 2 : ℝ) • (A - H) = A
    rw [← smul_add, sub_eq_add_neg, add_add_add_comm, add_neg_cancel, add_zero, ← two_smul ℝ,
      smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  · change 1 / 2 * (A + H).det + 1 / 2 * (A - H).det = d
    rw [← mul_add, det_midpoint, hdet]
    ring

theorem poly_limit {G : ℕ → Mat → ℝ} {F : Mat → ℝ} (hg : ∀ n, Polyconvex (G n))
    (hn : ∀ n A, 0 ≤ G n A)
    (ht : ∀ A, Tendsto (fun n ↦ G n A) atTop (𝓝 (F A))) : Polyconvex F := by
  choose P hP hrep using hg
  let Q (n : ℕ) (z : Mat × ℝ) := max (P n z) 0
  have hQ (n : ℕ) : ConvexOn ℝ univ (Q n) :=
    (hP n).sup (convexOn_const 0 convex_univ)
  have hQrep (n : ℕ) (A : Mat) : Q n (A, A.det) = G n A := by
    simp only [Q, hrep, max_eq_left (hn n A)]
  have hupper (z : Mat × ℝ) : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ Q n z) := by
    obtain ⟨B, C, hz⟩ := limit_graph_midpoint z
    have hB := (ht B).eventually (gt_mem_nhds (lt_add_one (F B)))
    have hC := (ht C).eventually (gt_mem_nhds (lt_add_one (F C)))
    refine isBoundedUnder_of_eventually_le (a := (F B + F C) / 2 + 1) ?_
    filter_upwards [hB, hC] with n hnB hnC
    have h := (hQ n).2 (mem_univ (B, B.det)) (mem_univ (C, C.det))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hz, hQrep, hQrep] at h
    simp only [smul_eq_mul] at h
    linarith only [h, hnB, hnC]
  have hlower (z : Mat × ℝ) : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ Q n z) :=
    isCoboundedUnder_le_of_le atTop fun n ↦ le_max_right (P n z) 0
  let L (z : Mat × ℝ) := limsup (fun n ↦ Q n z) atTop
  refine ⟨L, ⟨convex_univ, ?_⟩, ?_⟩
  · intro x _ y _ a b ha hb hab
    change L (a • x + b • y) ≤ a * L x + b * L y
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    let ε := c - (a * L x + b * L y)
    have hε : 0 < ε := sub_pos.mpr hc
    have hx : ∀ᶠ n in atTop, Q n x < L x + ε :=
      eventually_lt_add_pos_of_limsup_le (hupper x) (le_refl (L x)) hε
    have hy : ∀ᶠ n in atTop, Q n y < L y + ε :=
      eventually_lt_add_pos_of_limsup_le (hupper y) (le_refl (L y)) hε
    change limsup (fun n ↦ Q n (a • x + b • y)) atTop ≤ c
    refine limsup_le_of_le (hlower _) ?_
    filter_upwards [hx, hy] with n hnx hny
    have h := (hQ n).2 (mem_univ x) (mem_univ y) ha hb hab
    calc
      Q n (a • x + b • y) ≤ a * Q n x + b * Q n y := h
      _ ≤ a * (L x + ε) + b * (L y + ε) :=
        add_le_add (mul_le_mul_of_nonneg_left hnx.le ha) (mul_le_mul_of_nonneg_left hny.le hb)
      _ = a * L x + b * L y + (a + b) * ε := by ring
      _ = c := by rw [hab, one_mul]; dsimp only [ε]; ring
  · intro A
    have h : Tendsto (fun n ↦ Q n (A, A.det)) atTop (𝓝 (F A)) := by
      simpa only [hQrep] using ht A
    exact h.limsup_eq

end Paper1
