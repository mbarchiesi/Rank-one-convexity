import Paper1.SupportDefs
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Before the first root, minimize the difference at v = u via ray_difference.
The resulting scalar function is (-2*m/p) * u^p - a - 2*b*u - l*u^2.
Its derivative on (0,r) is -2H. Use antitoneOn_of_deriv_nonpos and include
zero by continuity. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem before_first_root {p a b l m r : ℝ} (hp : 1 < p) (hr : 0 < r)
    (hH : ∀ u ∈ Ico 0 r, 0 < comparisonH p b l m u)
    (hedge : supportPlane a b l r r < ray p m r r) :
    ∀ u ∈ Ico 0 r, ∀ v ≤ u, supportPlane a b l u v < ray p m u v := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  let D (u : ℝ) : ℝ := (-2 * m / p) * u ^ p - a - 2 * b * u - l * u ^ 2
  have hdiag (u : ℝ) : ray p m u u - supportPlane a b l u u = D u := by
    by_cases hu : u = 0
    · subst u
      simp [ray, supportPlane, D, Real.zero_rpow hp0.ne']
    · rw [ray, div_self hu, supportPlane]
      dsimp only [D]
      field_simp [hp0.ne']
      ring
  have hd (u : ℝ) : HasDerivAt D (-2 * comparisonH p b l m u) u := by
    have hpow := (Real.hasDerivAt_rpow_const (x := u) (p := p) (Or.inr hp.le)).const_mul
      (-2 * m / p)
    have hlin : HasDerivAt (fun x : ℝ ↦ 2 * b * x) (2 * b) u := by
      simpa only [mul_one] using (hasDerivAt_id' u).const_mul (2 * b)
    have hquad : HasDerivAt (fun x : ℝ ↦ l * x ^ 2) (l * (2 * u)) u := by
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
        (hasDerivAt_pow 2 u).const_mul l
    convert ((hpow.sub_const a).sub hlin).sub hquad using 1
    unfold comparisonH
    field_simp [hp0.ne']
    ring
  have hDiff : Differentiable ℝ D := fun u ↦ (hd u).differentiableAt
  have hanti : AntitoneOn D (Icc 0 r) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 r)
      hDiff.continuous.continuousOn hDiff.differentiableOn ?_
    intro u hu
    rw [interior_Icc] at hu
    rw [(hd u).deriv]
    linarith only [hH u ⟨hu.1.le, hu.2⟩]
  have hDr : 0 < D r := by
    rw [← hdiag r]
    exact sub_pos.mpr hedge
  intro u hu v huv
  have hDu : 0 < D u := hDr.trans_le (hanti ⟨hu.1, hu.2.le⟩ ⟨hr.le, le_rfl⟩ hu.2.le)
  have hmul := mul_le_mul_of_nonneg_left huv (hH u hu).le
  linarith only [hDu, hmul, ray_difference hp hu.1 a b l m v,
    ray_difference hp hu.1 a b l m u, hdiag u]

end Paper1
