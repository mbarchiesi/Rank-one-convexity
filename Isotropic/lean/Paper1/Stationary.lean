import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Compact

/-! Two scalar steps in the comparison. A differentiable minorant controls the
right slopes of a strictly convex function even when the latter is nonsmooth.
To globalize, maximize on a subinterval between c and any putative counterexample.
The hypothesis at stationary points is strictly one-sided to cover boundary contacts. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem strict_gain_of_minorant {f T : ℝ → ℝ}
    (hf : StrictConvexOn ℝ (Icc 0 1) f) (ht : T 0 = f 0)
    (hd : HasDerivAt T 0 0) (hl : ∀ᶠ t in 𝓝[>] (0 : ℝ), T t ≤ f t) :
    f 0 < f 1 := by
  by_contra! hbad
  have hzero : (0 : ℝ) ∈ Icc 0 1 := by norm_num
  have hone : (1 : ℝ) ∈ Icc 0 1 := by norm_num
  have hhalf : (1 / 2 : ℝ) ∈ Icc 0 1 := by norm_num
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hneg : (f (1 / 2) - f 0) / (1 / 2 - 0) < 0 :=
    (hf.secant_strict_mono_aux2 hzero hone hhalf_pos (by norm_num)).trans_le
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hbad) (by norm_num))
  have hlim : Tendsto (slope T 0) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    (hasDerivAt_iff_tendsto_slope_left_right.mp hd).2
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 / 2 :=
    (eventually_lt_nhds hhalf_pos).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  have hle : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope T 0 t ≤ (f (1 / 2) - f 0) / (1 / 2 - 0) := by
    filter_upwards [hl, hpos, hsmall] with t hlt htpos htsmall
    rw [slope_def_field, ht]
    exact (div_le_div_of_nonneg_right (sub_le_sub_right hlt _) (sub_nonneg.mpr htpos.le)).trans
      (hf.convexOn.secant_mono_aux2 hzero hhalf htpos htsmall)
  exact (not_lt_of_ge (le_of_tendsto hlim hle)) hneg

theorem radial_strict_min {K : ℝ → ℝ} {a c b : ℝ} (hac : a < c) (hcb : c < b)
    (hc : ContinuousOn K (Icc a b))
    (hmin : ∀ᶠ u in 𝓝[≠] c, K c < K u)
    (hcrit : ∀ u ∈ Ioo a b, deriv K u = 0 → ∀ᶠ v in 𝓝[<] u, K u < K v) :
    ∀ x ∈ Icc a b, x ≠ c → K c < K x := by
  intro x hx hxc
  by_contra! hbad
  let l := min c x
  let r := max c x
  have hlr : l < r := min_lt_max.mpr hxc.symm
  have hend : (l = c ∧ r = x) ∨ (l = x ∧ r = c) := by
    rcases le_total c x with h | h
    · exact Or.inl ⟨min_eq_left h, max_eq_right h⟩
    · exact Or.inr ⟨min_eq_right h, max_eq_left h⟩
  have hl : a ≤ l := le_min hac.le hx.1
  have hr : r ≤ b := max_le hcb.le hx.2
  have hcin : c ∈ Icc l r := ⟨min_le_left _ _, le_max_left _ _⟩
  have haway : Ioo l r ⊆ ({c}ᶜ : Set ℝ) := by
    intro y hy hyc
    have hyc' : y = c := hyc
    subst y
    rcases hend with ⟨hlc, _⟩ | ⟨_, hrc⟩
    · exact (ne_of_lt hy.1) hlc
    · exact (ne_of_lt hy.2) hrc.symm
  have : NeBot (𝓝[Ioo l r] c) := mem_closure_iff_nhdsWithin_neBot.mp (by
    rw [closure_Ioo hlr.ne]
    exact hcin)
  have hinside : ∀ᶠ y in 𝓝[Ioo l r] c, y ∈ Ioo l r := self_mem_nhdsWithin
  obtain ⟨y, hy, hyc⟩ := (hinside.and (hmin.filter_mono (nhdsWithin_mono _ haway))).exists
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨c, hcin⟩
    (hc.mono (Icc_subset_Icc hl hr))
  have hcm : K c < K m := hyc.trans_le (isMaxOn_iff.mp hmax y (Ioo_subset_Icc_self hy))
  have hxm : K x < K m := hbad.trans_lt hcm
  have hends : K l < K m ∧ K r < K m := by
    rcases hend with ⟨hlc, hrx⟩ | ⟨hlx, hrc⟩
    · rw [hlc, hrx]
      exact ⟨hcm, hxm⟩
    · rw [hlx, hrc]
      exact ⟨hxm, hcm⟩
  have hmi : m ∈ Ioo l r :=
    ⟨lt_of_le_of_ne hm.1 (fun h ↦ hends.1.ne (congrArg K h)),
     lt_of_le_of_ne hm.2 (fun h ↦ hends.2.ne (congrArg K h.symm))⟩
  have hn := Icc_mem_nhds hmi.1 hmi.2
  have hderiv : deriv K m = 0 := (hmax.isLocalMax hn).deriv_eq_zero
  have hmab : m ∈ Ioo a b := ⟨hl.trans_lt hmi.1, hmi.2.trans_le hr⟩
  have hleft : ∀ᶠ v in 𝓝[<] m, v ∈ Icc l r := nhdsWithin_le_nhds hn
  obtain ⟨v, hv, hstrict⟩ := (hleft.and (hcrit m hmab hderiv)).exists
  exact (not_lt_of_ge (isMaxOn_iff.mp hmax v hv)) hstrict

end Paper1
