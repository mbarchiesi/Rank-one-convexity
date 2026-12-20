import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Paper1.Profile
import Paper1.Shear

/-! Weak Baker–Ericksen inequality for every supporting slope in the open interval.
We take the secant on the left in the variable u rather than its square. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

def SupportsAt (g : ℝ → ℝ) (w q : ℝ) : Prop :=
  ∀ z ∈ Icc (-1 : ℝ) 1, g w + (z - w) * q ≤ g z

theorem weakBE {p : ℝ} {F : Mat → ℝ} (hp : 0 < p) (hi : Isotropic F)
    (hh : Homogeneous p F) (hr : RankOneConvex F) {w q : ℝ} (hw : |w| < 1)
    (hq : SupportsAt (profile F) w q) :
    0 ≤ p * profile F w - 2 * w * q := by
  let g := profile F
  let f (z : ℝ) := z ^ p * (g w + (w / z^2 - w) * q)
  have hd : HasDerivAt f (p * g w - 2*w*q) 1 := by
    have hu := hasDerivAt_id' (1 : ℝ)
    have hpow := hu.rpow_const (p := p) (Or.inl one_ne_zero)
    have hdiv := (hasDerivAt_const (1 : ℝ) w).div (hu.pow 2) (by norm_num)
    have hh' := hpow.mul (((hdiv.sub_const w).mul_const q).const_add (g w))
    convert hh' using 1
    simp
    ring
  have upper (z : ℝ) (hz : 0 < z) (hz' : z < 1) (hzw : |w| < z^2) : f z ≤ f 1 := by
    have hzz : z^2 ≤ 1 := by nlinarith
    have hm := shear_monotone
      (W := fun u v ↦ u ^ p * g (v / u)) hr (profile_rep hp hi hh) hzw.le hzz
    rw [Real.sqrt_sq hz.le, Real.sqrt_one, ← div_mul_eq_div_div, ← sq] at hm
    have hmem : w / z^2 ∈ Icc (-1 : ℝ) 1 := by
      rw [mem_Icc, ← abs_le, abs_div, abs_of_nonneg (sq_nonneg z)]
      exact (div_le_one (by positivity)).mpr hzw.le
    have hlow : f z ≤ z ^ p * g (w / z^2) :=
      mul_le_mul_of_nonneg_left (hq _ hmem) (Real.rpow_nonneg hz.le _)
    exact hlow.trans (by simpa [f] using hm)
  apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hsq : ∀ᶠ z : ℝ in 𝓝 (1 : ℝ), |w| < z^2 :=
    (continuousAt_id.pow 2).eventually (Ioi_mem_nhds (by simpa using hw))
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hsq,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with z hz hzw hpz
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (upper z hpz hz hzw))
    (sub_nonpos.mpr (le_of_lt hz))

end Paper1
