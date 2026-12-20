import Paper1.Core
import Paper1.Tangent
import Paper1.LocalGrowth

/-! The local comparison for opposite increments, including w = -1.
At y = w the first derivative vanishes and the second derivative is (p - 1) (1 - w) b.
Use strict_min_of_second. The coefficient of y has derivative J < 0 at 1,
so use sign_of_negative_derivative and the sign of (x - 1) (y - w). -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem opposite_gain {p b l w g q : ℝ} (hp : 1 < p) (hb : 0 < b) (hw : w < 1)
    (hq : q = b + l) (hg : p * g = b * (1 + w) + 2 * l * w)
    (hj : b + (p - 2) * q < 0) :
    ∀ᶠ x in 𝓝[≠] (1 : ℝ), ∀ y : ℝ, (x - 1) * (y - w) ≤ 0 →
      tangentGap p b l w g q 1 w < tangentGap p b l w g q x y := by
  let F := fun x : ℝ ↦ x ^ p * (g - w * q) + (q * w) * x ^ (p - 1) - (b + l * w) * x - b * w
  let D := fun x : ℝ ↦
    p * x ^ (p - 1) * (g - w * q) + (q * w) * ((p - 1) * x ^ (p - 1 - 1)) - (b + l * w)
  have hD : ∀ᶠ x in 𝓝 (1 : ℝ), HasDerivAt F (D x) x := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    have h₁ := Real.hasDerivAt_rpow_const (x := x) (p := p) (Or.inl hx.ne')
    have h₂ := Real.hasDerivAt_rpow_const (x := x) (p := p - 1) (Or.inl hx.ne')
    exact (((h₁.mul_const (g - w * q)).add (h₂.const_mul (q * w))).sub
      (hasDerivAt_const_mul (b + l * w))).sub_const (b * w)
  have hDzero : D 1 = 0 := by
    calc
      D 1 = p * g - q * w - (b + l * w) := by simp only [D, Real.one_rpow, mul_one]; ring
      _ = 0 := by rw [hg, hq]; ring
  have hDderiv : HasDerivAt D ((p - 1) * (1 - w) * b) 1 := by
    have h₁ := Real.hasDerivAt_rpow_const (x := 1) (p := p - 1) (Or.inl one_ne_zero)
    have h₂ := Real.hasDerivAt_rpow_const (x := 1) (p := p - 1 - 1) (Or.inl one_ne_zero)
    have h := ((((h₁.const_mul p).mul_const (g - w * q)).add
      ((h₂.const_mul (p - 1)).const_mul (q * w))).sub_const (b + l * w))
    simp only [Real.one_rpow, mul_one] at h
    have ha : p * (p - 1) * (g - w * q) + (q * w) * ((p - 1) * (p - 1 - 1)) =
        (p - 1) * (1 - w) * b := by
      calc
        _ = (p - 1) * (p * g - 2 * w * q) := by ring
        _ = _ := by rw [hg, hq]; ring
    rw [ha] at h
    exact h
  have hmin := strict_min_of_second hD hDzero hDderiv
    (mul_pos (mul_pos (sub_pos.mpr hp) (sub_pos.mpr hw)) hb)
  let C := fun x : ℝ ↦ q * x ^ (p - 1) - b - l * x
  have hCzero : C 1 = 0 := by simp only [C, Real.one_rpow, mul_one, hq]; ring
  have hCderiv : HasDerivAt C (b + (p - 2) * q) 1 := by
    have h₁ := Real.hasDerivAt_rpow_const (x := 1) (p := p - 1) (Or.inl one_ne_zero)
    have h := ((h₁.const_mul q).sub_const b).sub (hasDerivAt_const_mul l)
    simp only [Real.one_rpow, mul_one] at h
    have ha : q * (p - 1) - l = b + (p - 2) * q := by rw [hq]; ring
    rw [ha] at h
    exact h
  have hsign := sign_of_negative_derivative hCzero hCderiv hj
  filter_upwards [hmin, hsign] with x hx hxc
  intro y hy
  have hsq : 0 < (x - 1) ^ 2 := sq_pos_of_ne_zero (fun he ↦ by simp [he] at hxc)
  have hprod : 0 ≤ C x * (y - w) := by
    apply nonneg_of_mul_nonneg_right (a := (x - 1) ^ 2) _ hsq
    calc
      0 ≤ ((x - 1) * C x) * ((x - 1) * (y - w)) := mul_nonneg_of_nonpos_of_nonpos hxc.le hy
      _ = (x - 1) ^ 2 * (C x * (y - w)) := by ring
  calc
    tangentGap p b l w g q 1 w = F 1 := by dsimp [tangentGap, F]; ring
    _ < F x := hx
    _ ≤ F x + C x * (y - w) := le_add_of_nonneg_right hprod
    _ = tangentGap p b l w g q x y := by dsimp [tangentGap, F, C]; ring

end Paper1
