import Paper1.QCOperations
import Paper1.TwoForms
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! Use ray_difference with a=b=l=0 for continuity at the origin. At the interface the two branches agree. For a truncation of the ray alone the inner plane has no linear term. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem ray_continuous {p : ℝ} (hp : 1 < p) (m : ℝ) :
    Continuous (onCone (ray p m)) := by
  have heq : onCone (ray p m) = fun A : Mat ↦
      m * ((p - 2) / p) * (s A + t A) ^ p - m * (s A + t A) ^ (p - 1) * (s A - t A) := by
    funext A
    have hu : 0 ≤ s A + t A := by
      unfold s t
      positivity
    simpa [onCone, supportPlane, comparisonH] using ray_difference hp hu 0 0 0 m (s A - t A)
  rw [heq]
  have hpow (r : ℝ) (hr : 0 ≤ r) : Continuous (fun A : Mat ↦ (s A + t A) ^ r) :=
    (Real.continuous_rpow_const hr).comp (s_continuous.add t_continuous)
  exact (continuous_const.mul (hpow p (zero_lt_one.trans hp).le)).sub
    ((continuous_const.mul (hpow (p - 1) (sub_pos.mpr hp).le)).mul
      (s_continuous.sub t_continuous))

theorem glue_continuous {p a b l m R c : ℝ} (hp : 1 < p)
    (hg : ∀ v, ray p m R v - supportPlane a b l R v = c) :
    Continuous (onCone (glue p a b l m R c)) := by
  have hplane : Continuous (onCone (supportPlane a b l)) := by
    rw [plane_formula]
    have hdet : Continuous (fun A : Mat ↦ A.det) := continuous_id.matrix_det
    exact (continuous_const.add (continuous_const.mul
      (continuous_const.mul s_continuous))).add (continuous_const.mul hdet)
  have hray : Continuous (fun A : Mat ↦ onCone (ray p m) A - c) :=
    (ray_continuous hp m).sub continuous_const
  exact hplane.if_le hray (s_continuous.add t_continuous) continuous_const (fun A h ↦ by
    change s A + t A = R at h
    change supportPlane a b l (s A + t A) (s A - t A) =
      ray p m (s A + t A) (s A - t A) - c
    rw [h]
    linarith only [hg (s A - t A)])

theorem ray_interface {p m R : ℝ} (hp : 1 < p) (hm : 0 < m * (p - 2)) (hR : 0 < R) :
    let a := m * ((p - 2) / p) * R ^ p
    let l := -m * R ^ (p - 2)
    comparisonH p 0 l m R = 0 ∧ 0 < l + m * (p - 1) * R ^ (p - 2) ∧
    ∀ v, ray p m R v - supportPlane a 0 l R v = 0 := by
  dsimp only
  have hpow : R ^ (p - 1) = R ^ (p - 2) * R := by
    rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one hR.ne']
  have hzero : comparisonH p 0 (-m * R ^ (p - 2)) m R = 0 := by
    rw [comparisonH, hpow]
    ring
  refine ⟨hzero, ?_, ?_⟩
  · nlinarith only [mul_pos hm (Real.rpow_pos_of_pos hR (p - 2))]
  · intro v
    rw [ray_difference hp hR.le, hzero]
    ring

end Paper1
