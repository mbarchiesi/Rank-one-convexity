import Paper1.WeakBE
import Paper1.LocalComparison
import Mathlib.Analysis.Convex.Deriv

/-! The endpoint slope follows from the symmetry g(t) = t^p g(1/t) for t>0.
Use a supporting slope d of the extended convex profile at 1. The reflected
line yields a differentiable minorant of slope p*g(1)-d and hence a support
by convexity. Average both lines. Obtain the symmetry by signed_isotropy
or by the quarter turn interchanging the diagonal entries. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

private lemma support_univ {g : ℝ → ℝ} (hc : ConvexOn ℝ univ g) (w : ℝ) :
    ∃ d : ℝ, ∀ z : ℝ, g w + (z - w) * d ≤ g z := by
  let d := derivWithin g (Ioi w) w
  have hw : w ∈ interior (univ : Set ℝ) := by simp
  refine ⟨d, ?_⟩
  intro z
  rcases lt_trichotomy z w with hz | rfl | hz
  · have hs : slope g z w ≤ d := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ _) hw hz).trans
      (hc.leftDeriv_le_rightDeriv_of_mem_interior hw)
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hz)] at hs
    linarith only [hs]
  · simp
  · have hs : d ≤ slope g w z := hc.rightDeriv_le_slope_of_mem_interior hw (mem_univ _) hz
    rw [slope_def_field, le_div_iff₀ (sub_pos.mpr hz)] at hs
    linarith only [hs]

theorem support_exists {g : ℝ → ℝ} (hc : ConvexOn ℝ univ g) (w : ℝ) :
    ∃ q, SupportsAt g w q := by
  obtain ⟨d, hd⟩ := support_univ hc w
  exact ⟨d, fun z _ ↦ hd z⟩

private lemma profile_reciprocal {p : ℝ} {F : Mat → ℝ} (hi : Isotropic F)
    (hh : Homogeneous p F) {x : ℝ} (hx : 0 < x) :
    profile F x = x ^ p * profile F x⁻¹ := by
  let U : Mat := !![0, -1; 1, 0]
  let V : Mat := !![0, 1; -1, 0]
  have hU : U ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    norm_num [U, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  have hV : V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
    norm_num [V, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  have hrot : U * (!![1, 0; 0, x] : Mat) * V = !![x, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, V, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
        Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
  have hscale : x • (!![1, 0; 0, x⁻¹] : Mat) = !![x, 0; 0, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [hx.ne']
  calc
    profile F x = F (!![x, 0; 0, 1] : Mat) := by
      simpa only [profile, hrot] using (hi U V hU hV (!![1, 0; 0, x] : Mat)).symm
    _ = x ^ p * profile F x⁻¹ := by
      simpa only [profile, hscale] using hh x hx (!![1, 0; 0, x⁻¹] : Mat)

private lemma left_support_of_minorant {g f : ℝ → ℝ} {w d : ℝ}
    (hc : ConvexOn ℝ univ g) (heq : f w = g w) (hd : HasDerivAt f d w)
    (hbelow : ∀ᶠ x in 𝓝 w, f x ≤ g x) (z : ℝ) (hz : z ≤ w) :
    g w + (z - w) * d ≤ g z := by
  have hw : w ∈ interior (univ : Set ℝ) := by simp
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp
    (hc.hasDerivWithinAt_leftDeriv_of_mem_interior hw)
  have hlim' := (hasDerivAt_iff_tendsto_slope_left_right.mp hd).1
  have hder : derivWithin g (Iio w) w ≤ d := by
    apply le_of_tendsto_of_tendsto hlim hlim'
    filter_upwards [hbelow.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with x hx (hxw : x < w)
    rw [slope_def_field, slope_def_field, heq, div_le_div_right_of_neg (sub_neg.mpr hxw)]
    exact sub_le_sub_right hx _
  rcases hz.eq_or_lt with rfl | hzw
  · simp
  · have hs := (hc.slope_le_leftDeriv_of_mem_interior (mem_univ z) hw hzw).trans hder
    rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hzw)] at hs
    linarith only [hs]

theorem endpoint_support {p : ℝ} {F : Mat → ℝ} (hi : Isotropic F)
    (hh : Homogeneous p F) (hr : RankOneConvex F) :
    SupportsAt (profile F) 1 (p * profile F 1 / 2) := by
  have hc := profile_convex hr
  obtain ⟨d, hs⟩ := support_univ hc 1
  let f : ℝ → ℝ := fun x ↦ x ^ p * (profile F 1 + (x⁻¹ - 1) * d)
  have heq : f 1 = profile F 1 := by simp [f]
  have hfd : HasDerivAt f (p * profile F 1 - d) 1 := by
    have hpow := Real.hasDerivAt_rpow_const (x := 1) (p := p) (Or.inl one_ne_zero)
    have hinv := hasDerivAt_inv (x := (1 : ℝ)) one_ne_zero
    have h := hpow.fun_mul (((hinv.sub_const 1).mul_const d).const_add (profile F 1))
    simpa [f, sub_eq_add_neg] using h
  have hbelow : ∀ᶠ x in 𝓝 (1 : ℝ), f x ≤ profile F x := by
    filter_upwards [eventually_gt_nhds (zero_lt_one : (0 : ℝ) < 1)] with x hx
    rw [profile_reciprocal hi hh hx]
    exact mul_le_mul_of_nonneg_left (hs x⁻¹) (Real.rpow_nonneg hx.le p)
  intro z hz
  have hleft := left_support_of_minorant hc heq hfd hbelow z hz.2
  linarith only [hleft, hs z]

end Paper1
