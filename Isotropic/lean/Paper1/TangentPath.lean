import Paper1.Core
import Paper1.Tangent
import Paper1.LocalGrowth

/-! Stationarity of the differentiable minorant along arbitrary differentiable
paths through (1,w). The second theorem compares the tangent to the profile
using its supporting slope, x positive, and rpow_sub_one. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem tangent_stationary {p b l w g q : ℝ} (hq : q = b + l)
    (hg : p * g = b * (1 + w) + 2 * l * w)
    {X Y : ℝ → ℝ} (hX : DifferentiableAt ℝ X 0) (hY : DifferentiableAt ℝ Y 0)
    (hx : X 0 = 1) (hy : Y 0 = w) :
    HasDerivAt (fun r ↦ tangentGap p b l w g q (X r) (Y r)) 0 0 := by
  have hx₀ : X 0 ≠ 0 := by simp [hx]
  have hpow := hX.hasDerivAt.rpow_const (p := p) (Or.inl hx₀)
  have hpow' := hX.hasDerivAt.rpow_const (p := p - 1) (Or.inl hx₀)
  have hderiv := (((hpow.mul_const (g - w * q)).add
    ((hY.hasDerivAt.const_mul q).mul hpow')).sub
    ((hX.hasDerivAt.add hY.hasDerivAt).const_mul b)).sub
    ((hX.hasDerivAt.const_mul l).mul hY.hasDerivAt)
  simp only [hx, hy, Real.one_rpow, mul_one] at hderiv
  have hcoeffX : p * (g - w * q) + q * w * (p - 1) - b - l * w = 0 := by
    rw [hq]
    nlinarith only [hg]
  have hcoeffY : q - b - l = 0 := by rw [hq]; ring
  unfold tangentGap
  convert hderiv using 1
  nlinarith only [congrArg (fun c : ℝ ↦ deriv X 0 * c) hcoeffX,
    congrArg (fun c : ℝ ↦ deriv Y 0 * c) hcoeffY]

theorem tangent_lower {p b l w q x y : ℝ} {g : ℝ → ℝ} (hx : 0 < x)
    (hy : |y| ≤ x) (hs : ∀ z ∈ Icc (-1 : ℝ) 1, g w + (z - w) * q ≤ g z) :
    tangentGap p b l w (g w) q x y ≤
      x ^ p * g (y / x) - b * (x + y) - l * x * y := by
  have hratio : |y / x| ≤ 1 := by
    rw [abs_div, abs_of_pos hx, div_le_iff₀ hx, one_mul]
    exact hy
  have hsupport := mul_le_mul_of_nonneg_left (hs (y / x) (abs_le.mp hratio))
    (Real.rpow_nonneg hx.le p)
  have hfactor :
      x ^ p * (g w - w * q) + q * y * x ^ (p - 1) =
        x ^ p * (g w + (y / x - w) * q) := by
    rw [Real.rpow_sub_one hx.ne']
    ring
  rw [tangentGap, hfactor]
  exact sub_le_sub_right (sub_le_sub_right hsupport _) _

end Paper1
