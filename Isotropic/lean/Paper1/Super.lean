import Paper1.TwoForms
import Paper1.Quadratic
import Paper1.FixedPlane
import Paper1.BeyondRoot
import Paper1.LiftPlane
import Paper1.DenseSupport
import Paper1.PolyLimit

/-! Theorem 1.2(i), sufficiency. Use the projected plane at interior contacts.
Continuity extends the finite convex envelope to both boundary orientations,
and pointwise convergence removes the strict perturbation. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem TwoForms.pc {p z : ℝ} {F : Mat → ℝ} (h : TwoForms p F z)
    (hr : Regular p F) (hp : 2 < p) (hn : ∀ A, 0 ≤ F A) : PcContact F z := by
  have hp0 := zero_lt_one.trans hr.hp
  have hnn (u v : ℝ) (hv : |v| ≤ u) : 0 ≤ liftProfile p (profile F) u v :=
    mul_nonneg (Real.rpow_nonneg ((abs_nonneg v).trans hv) p) (hn _)
  rcases h with ⟨C, q, hC, hval, hlow⟩ | ⟨a, b, l, m, R, c, d⟩
  · have hk : |(2 - p) * q| ≤ p * C := by
      rwa [show 2 - p = -(p - 2) by ring, neg_mul, abs_neg]
    refine lift_plane_contact (a := -(p - 1) * C) (l := (p - 1) * q)
      hp0 hr.iso hr.hom hk ?_ ?_
    · intro u v hv
      apply (fixed_plane_bound hp hC hv).trans
      refine max_le ?_ (hnn u v hv)
      have hu := (abs_nonneg v).trans hv
      have hy : v / u ∈ Icc (-1 : ℝ) 1 := by
        rcases hu.eq_or_lt with he | hu'
        · simp [← he]
        rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hu']
        exact (div_le_one hu').mpr hv
      exact mul_le_mul_of_nonneg_left (hlow _ hy) (Real.rpow_nonneg hu _)
    · linarith only [hval]
  · refine lift_plane_contact (a := a) (l := l) hp0 hr.iso hr.hom
      (show |b| ≤ b from (abs_of_pos d.hb).le) ?_ ?_
    · intro u v hv
      rw [show a + b * u + b * v + l * u * v = supportPlane a b l u v by
        unfold supportPlane; ring]
      rcases le_total u R with hu | hu
      · exact d.plane u v hv hu
      exact (beyond_root hp d.hb d.hj d.hn d.hm d.h₁ d.hR d.hz hu).trans
        (max_le (d.below u v hv) (hnn u v hv))
    · rw [← d.touch, supportPlane]
      ring

theorem Regular.pc {p : ℝ} {F : Mat → ℝ} (hr : Regular p F)
    (hp : 2 < p) (hn : ∀ A, 0 ≤ F A) : Polyconvex F := by
  apply poly_dense interior_dense hr.continuous
  intro A hA
  apply PcContact.rescale hr.hom A hA
  rcases hr.choose (normalize_moduli A hA).2.2.2 with h | h
  · exact h.pc hr hp hn
  · exact (h.pc hr.mirror_reg hp (fun _ ↦ hn _)).reflect

theorem super_suff : TargetSuperSuff := by
  intro p F hp hc hi hh hr hp' hn
  let G (n : ℕ) := perturb p (1 / ((n : ℝ) + 1)) F
  have hnG (n : ℕ) (A : Mat) : 0 ≤ G n A := add_nonneg (hn _) (by positivity)
  have hG (n : ℕ) : Regular p (G n) := perturb_regular hp hc hi hh hr (by positivity)
  refine poly_limit (fun n ↦ (hG n).pc hp' (hnG n)) hnG ?_
  intro A
  simpa only [G, perturb, zero_mul, add_zero] using
    (tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (‖A‖ ^ p)).const_add (F A)

theorem classification : Target12 := ⟨super_nec, super_suff, quadratic, sub_nec, sub_suff⟩

end Paper1
