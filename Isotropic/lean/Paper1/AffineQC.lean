import Paper1.QCOperations
import Paper1.TwoForms

/-! A power of u plus one oriented ray gives each admissible affine profile. For p=2 the signed term is the determinant. The reflected orientation follows from CQC.reflect. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem affine_of_rays (ha : DiskQC) {p C q : ℝ} (hp : 1 < p)
    (hpower : MorreyQC (onCone (fun u _ ↦ u ^ p)))
    (hray : ∀ m : ℝ, 0 < m * (p - 2) → CQC (onCone (ray p m)))
    (hk : |(p - 2) * q| ≤ p * C) :
    CQC (onCone (liftProfile p (fun y ↦ C + q * y))) := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hC : 0 ≤ C := nonneg_of_mul_nonneg_right ((abs_nonneg _).trans hk) hp0
  have hpow : CQC (onCone (fun u _ ↦ u ^ p)) :=
    ⟨(Real.continuous_rpow_const hp0.le).comp (s_continuous.add t_continuous), hpower⟩
  by_cases hq : q = 0
  · subst q
    convert hpow.mul hC using 1
    funext A
    simp [onCone, liftProfile, mul_comm]
  by_cases hp2 : p = 2
  · subst p
    convert (hpow.mul hC).add (det_cqc ha q) using 1
    funext A
    simp only [onCone, liftProfile, Real.rpow_two, ← det_moduli A]
    by_cases hu : s A + t A = 0
    · simp [hu]
    · field_simp [hu]
  have hcoef (m : ℝ) (hm : m * (p - 2) ≤ p * C) : 0 ≤ C - m * ((p - 2) / p) := by
    rw [sub_nonneg, ← mul_div_assoc, div_le_iff₀ hp0]
    exact hm.trans_eq (mul_comm p C)
  rcases lt_or_gt_of_ne (mul_ne_zero hq (sub_ne_zero.mpr hp2)) with hneg | hpos
  · have hm : 0 < (-q) * (p - 2) := by
      rw [neg_mul]
      exact neg_pos.mpr hneg
    have hbound : (-q) * (p - 2) ≤ p * C := by
      simpa only [mul_comm (p - 2) q, abs_of_neg hneg, neg_mul] using hk
    convert (hpow.mul (hcoef (-q) hbound)).add (hray (-q) hm) using 1
    funext A
    dsimp only [onCone, liftProfile, ray]
    ring
  · have hbound : q * (p - 2) ≤ p * C := by
      simpa only [mul_comm (p - 2) q, abs_of_pos hpos] using hk
    convert (hpow.mul (hcoef q hbound)).add (hray q hpos).reflect using 1
    funext A
    simp only [onCone, liftProfile, ray, mirror, s_reflect, t_reflect]
    rw [add_comm (t A) (s A)]
    ring

end Paper1
