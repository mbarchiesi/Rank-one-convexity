import Paper1.Endpoint
import Paper1.Subgradient
import Paper1.FrobPower
import Paper1.Blocks
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! A strict approximation that leaves corners of the profile in place. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

def perturb (p ε : ℝ) (F : Mat → ℝ) (A : Mat) := F A + ε * ‖A‖ ^ p

structure Regular (p : ℝ) (F : Mat → ℝ) : Prop where
  hp : 1 < p
  continuous : Continuous F
  iso : Isotropic F
  hom : Homogeneous p F
  strict : StrictRankOne F
  be : ∀ w q : ℝ, |w| < 1 → SupportsAt (profile F) w q →
    0 < p * profile F w - 2 * w * q

theorem Regular.roc {p : ℝ} {F : Mat → ℝ} (h : Regular p F) : RankOneConvex F := by
  intro A H hd
  by_cases he : H = 0
  · subst H
    simpa using (convexOn_const (F A) (convex_univ : Convex ℝ (univ : Set ℝ)))
  exact (h.strict A H hd he).convexOn

theorem Regular.strict_profile {p : ℝ} {F : Mat → ℝ} (h : Regular p F) :
    StrictConvexOn ℝ (Icc (-1) 1) (profile F) := by
  let A : Mat := !![1, 0; 0, 0]
  let H : Mat := !![0, 0; 0, 1]
  have hn : H ≠ 0 := by
    intro he
    have := congrArg (fun M : Mat ↦ M 1 1) he
    simp [H] at this
  have he (z : ℝ) : A + z • H = !![1, 0; 0, z] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, H]
  have hc := h.strict A H (by simp [Matrix.det_fin_two, H]) hn
  simp_rw [he] at hc
  exact hc.subset (subset_univ _) (convex_Icc _ _)

theorem perturb_regular {p ε : ℝ} {F : Mat → ℝ} (hp : 1 < p) (hc : Continuous F)
    (hi : Isotropic F) (hh : Homogeneous p F) (hr : RankOneConvex F) (he : 0 < ε) :
    Regular p (perturb p ε F) := by
  have hp0 := zero_lt_one.trans hp
  refine ⟨hp, hc.add (continuous_const.mul
    ((Real.continuous_rpow_const hp0.le).comp continuous_norm)), ?_, ?_, ?_, ?_⟩
  · intro U V hU hV A
    have hf : ‖U * A * V‖ ^ p = ‖A‖ ^ p := frob_iso p U V hU hV A
    simp only [perturb, hi U V hU hV A, hf]
  · intro r hr' A
    rw [perturb, perturb, hh r hr', norm_smul, Real.norm_of_nonneg hr'.le,
      Real.mul_rpow hr'.le (norm_nonneg A)]
    ring
  · intro A H hd hn
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have h₁ := (hr A H hd).2 hx hy ha.le hb.le hab
    have h₂ := (frob_strict hp A H hd hn).2 hx hy hxy ha hb hab
    simp only [perturb, smul_eq_mul] at h₁ h₂ ⊢
    linarith only [h₁, mul_lt_mul_of_pos_left h₂ he]
  · intro w q hw hq
    have hid (z : ℝ) : profile (perturb p ε F) z =
        profile F z + ε * (1 + z^2) ^ (p / 2) := by
      rw [← frob_profile]
      rfl
    obtain ⟨d, hd, hg⟩ := radial_gain hp0 hw he
    have ht : SupportsAt (fun z ↦ profile F z + ε * (1 + z^2) ^ (p / 2)) w q := by
      rw [← show profile (perturb p ε F) = _ from funext hid]
      exact hq
    have hsub := support_sub_smooth (profile_convex hr) hw hd ht
    have hweak := weakBE hp0 hi hh hr hw hsub
    rw [hid]
    linarith only [hweak, hg]

theorem perturb_converges {p : ℝ} (hp : 1 < p) (F : Mat → ℝ)
    (K : Set Mat) (hK : IsCompact K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ A ∈ K, |perturb p (1 / ((n : ℝ) + 1)) F A - F A| ≤ ε := by
  have h : Continuous (fun A : Mat ↦ ‖A‖ ^ p) :=
    (Real.continuous_rpow_const (zero_lt_one.trans hp).le).comp continuous_norm
  obtain ⟨M, hM⟩ := hK.bddAbove_image h.continuousOn
  have ht := tendsto_one_div_add_atTop_nhds_zero_nat.mul_const M
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with n hn
  intro A hA
  simp only [perturb, add_sub_cancel_left, abs_of_nonneg (by positivity :
    0 ≤ 1 / ((n : ℝ) + 1) * ‖A‖ ^ p)]
  exact (mul_le_mul_of_nonneg_left (hM (mem_image_of_mem _ hA)) (by positivity)).trans hn.le

end Paper1
