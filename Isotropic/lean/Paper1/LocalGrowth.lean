import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Two scalar local tests for the radial comparison. For strict growth,
subtract a small positive multiple of (x-c)^2 before applying the
second derivative test, or use MVT and the sign of the first derivative.
For the second test take the sign of the secant slope. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem strict_min_of_second {f d : ℝ → ℝ} {a c : ℝ}
    (hd : ∀ᶠ x in 𝓝 c, HasDerivAt f (d x) x)
    (hc : d c = 0) (hdd : HasDerivAt d a c) (ha : 0 < a) :
    ∀ᶠ x in 𝓝[≠] c, f c < f x := by
  let k := a / 4
  let g := fun x ↦ f x - k * (x - c) ^ 2
  let b := fun x ↦ d x - 2 * k * (x - c)
  have hlin (x : ℝ) : HasDerivAt (fun y ↦ y - c) 1 x := (hasDerivAt_id' x).sub_const c
  have hquad (x : ℝ) : HasDerivAt (fun y ↦ k * (y - c) ^ 2) (2 * k * (x - c)) x := by
    simpa [mul_assoc, mul_comm, mul_left_comm] using ((hlin x).fun_pow 2).const_mul k
  have hg : ∀ᶠ x in 𝓝 c, HasDerivAt g (b x) x := hd.mono fun x hx ↦ hx.sub (hquad x)
  have hderiv : deriv g =ᶠ[𝓝 c] b := hg.mono fun _ hx ↦ hx.deriv
  have hlin' : HasDerivAt (fun x ↦ 2 * k * (x - c)) (2 * k) c := by
    simpa only [mul_one] using (hlin c).const_mul (2 * k)
  have hb : HasDerivAt b (a - 2 * k) c := hdd.sub hlin'
  have hg' : deriv g c = 0 := by rw [hderiv.self_of_nhds]; simp [b, hc]
  have hg'' : 0 < deriv (deriv g) c := by
    rw [hderiv.deriv_eq, hb.deriv]
    dsimp [k]
    linarith only [ha]
  have hmin : IsLocalMin g c := isLocalMin_of_deriv_deriv_pos hg'' hg' hg.self_of_nhds.continuousAt
  have hle : ∀ᶠ x in 𝓝 c, g c ≤ g x := hmin
  filter_upwards [hle.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx hxc
  have hne : x ≠ c := by simpa only [mem_compl_iff, mem_singleton_iff] using hxc
  have hpos : 0 < k * (x - c) ^ 2 :=
    mul_pos (div_pos ha (by norm_num)) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hx' : f c ≤ f x - k * (x - c) ^ 2 := by simpa [g] using hx
  linarith only [hpos, hx']

theorem sign_of_negative_derivative {f : ℝ → ℝ} {a c : ℝ} (hc : f c = 0)
    (hd : HasDerivAt f a c) (ha : a < 0) :
    ∀ᶠ x in 𝓝[≠] c, (x - c) * f x < 0 := by
  filter_upwards [hd.tendsto_slope.eventually (eventually_lt_nhds ha), self_mem_nhdsWithin]
    with x hneg hxc
  have hne : x - c ≠ 0 := sub_ne_zero.mpr (by simpa only [mem_compl_iff, mem_singleton_iff] using hxc)
  rw [slope_def_field, hc, sub_zero] at hneg
  calc
    (x - c) * f x = (f x / (x - c)) * (x - c) ^ 2 := by
      rw [pow_two, ← mul_assoc, div_mul_cancel₀ _ hne, mul_comm]
    _ < 0 := mul_neg_of_neg_of_pos hneg (sq_pos_of_ne_zero hne)

end Paper1
