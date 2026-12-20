import Paper1.QCOperations
import Paper1.TwoForms

/-! Apply profile_rep and moduli_bound, including the zero matrix. Contact is at u=1. The moved case uses the plane inside R and the ray minus a positive gap elsewhere. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem affine_contact {p C q z : ℝ} {F : Mat → ℝ} (hr : Regular p F)
    (hqc : CQC (onCone (liftProfile p (fun y ↦ C + q * y))))
    (he : C + q * z = profile F z) (hl : ∀ y ∈ Icc (-1 : ℝ) 1, C + q * y ≤ profile F y) :
    QcContact F z := by
  have hrep := profile_rep (zero_lt_one.trans hr.hp) hr.iso hr.hom
  refine ⟨onCone (liftProfile p (fun y ↦ C + q * y)), hqc.1, hqc.2, ?_, ?_⟩
  · intro A
    have hmod := moduli_bound A
    have hu : 0 ≤ s A + t A := (abs_nonneg _).trans hmod
    have hratio : (s A - t A) / (s A + t A) ∈ Icc (-1 : ℝ) 1 := by
      rcases hu.eq_or_lt with hzero | hpos
      · simp [← hzero]
      · rw [mem_Icc, ← abs_le, abs_div, abs_of_pos hpos]
        exact (div_le_one hpos).mpr hmod
    rw [onCone, liftProfile, hrep A]
    exact mul_le_mul_of_nonneg_left (hl _ hratio) (Real.rpow_nonneg hu p)
  · intro A hu hv
    rw [onCone, liftProfile, hrep A, hu, hv]
    simpa only [Real.one_rpow, one_mul, div_one] using he

theorem moved_contact {p a b l m R c z : ℝ} {F : Mat → ℝ} (hr : Regular p F)
    (hqc : CQC (onCone (glue p a b l m R c))) (d : MovedData p F z a b l m R c) :
    QcContact F z := by
  have hrep := profile_rep (zero_lt_one.trans hr.hp) hr.iso hr.hom
  refine ⟨onCone (glue p a b l m R c), hqc.1, hqc.2, ?_, ?_⟩
  · intro A
    rw [onCone, hrep A, ← liftProfile]
    by_cases h : s A + t A ≤ R
    · rw [glue, ite_eq_left h]
      exact d.plane _ _ (moduli_bound A) h
    · rw [glue, ite_eq_right h]
      exact (sub_le_self _ d.pos.le).trans (d.below _ _ (moduli_bound A))
  · intro A hu hv
    rw [onCone, hrep A, hu, hv, glue, ite_eq_left d.hR.le]
    simpa only [Real.one_rpow, one_mul, div_one] using d.touch

end Paper1
