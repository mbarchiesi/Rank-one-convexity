import Paper1.WeakBE
import Paper1.LocalComparison
import Mathlib.Analysis.Convex.Deriv

/-! A differentiable summand translates the subdifferential of a convex function.
To subtract the summand, take secants on the segment from w to each y and let
the parameter tend to zero from above. Then compute the strict radial gain. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem support_sub_smooth {g h : ℝ → ℝ} {w q d : ℝ}
    (hc : ConvexOn ℝ univ g) (hw : |w| < 1) (hd : HasDerivAt h d w)
    (hs : SupportsAt (fun y ↦ g y + h y) w q) : SupportsAt g w (q - d) := by
  intro y hy
  let L : ℝ → ℝ := fun r ↦ w + r * (y - w)
  have hL : HasDerivAt L (y - w) 0 := by
    simpa only [L, one_mul] using (((hasDerivAt_id' (0 : ℝ)).mul_const (y - w)).const_add w)
  have hL₀ : L 0 = w := by simp [L]
  have hpath : HasDerivAt (fun r ↦ h (L r)) (d * (y - w)) 0 :=
    hd.comp_of_eq 0 hL hL₀.symm
  have hwmem : w ∈ Icc (-1 : ℝ) 1 := abs_le.mp hw.le
  have hlimit : (y - w) * q - (g y - g w) ≤ d * (y - w) := by
    apply ge_of_tendsto (hasDerivAt_iff_tendsto_slope_left_right.mp hpath).2
    have hrpos : ∀ᶠ r : ℝ in 𝓝[>] 0, 0 < r := self_mem_nhdsWithin
    have hrlt : ∀ᶠ r : ℝ in 𝓝[>] 0, r < 1 :=
      (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hrpos, hrlt] with r hr hrl
    have hsum : 1 - r + r = 1 := sub_add_cancel 1 r
    have hcombo : (1 - r) • w + r • y = L r := by
      simp only [L, smul_eq_mul]
      ring
    have hmem : L r ∈ Icc (-1 : ℝ) 1 := by
      rw [← hcombo]
      exact (convex_Icc (-1 : ℝ) 1) hwmem hy (sub_nonneg.mpr hrl.le) hr.le hsum
    have hconv := hc.2 (mem_univ w) (mem_univ y) (sub_nonneg.mpr hrl.le) hr.le hsum
    rw [hcombo] at hconv
    simp only [smul_eq_mul] at hconv
    have hsup := hs _ hmem
    change g w + h w + (L r - w) * q ≤ g (L r) + h (L r) at hsup
    have hdiff : L r - w = r * (y - w) := by simp [L]
    rw [hdiff] at hsup
    rw [slope_def_field, sub_zero, le_div_iff₀ hr, hL₀]
    nlinarith only [hconv, hsup]
  nlinarith only [hlimit]

theorem radial_gain {p w ε : ℝ} (hp : 0 < p) (hw : |w| < 1) (he : 0 < ε) :
    ∃ d : ℝ, HasDerivAt (fun y : ℝ ↦ ε * (1 + y^2) ^ (p / 2)) d w ∧
      0 < p * (ε * (1 + w^2) ^ (p / 2)) - 2 * w * d := by
  have hbase : 0 < 1 + w^2 := by positivity
  have hd : HasDerivAt (fun y : ℝ ↦ 1 + y^2) (2 * w) w := by
    simpa using ((hasDerivAt_id' w).fun_pow 2).const_add (1 : ℝ)
  let d := ε * (2 * w * (p / 2) * (1 + w^2) ^ (p / 2 - 1))
  refine ⟨d, (hd.rpow_const (p := p / 2) (Or.inl hbase.ne')).const_mul ε, ?_⟩
  have hsq : w^2 < (1 : ℝ)^2 := sq_lt_sq.mpr (by simpa only [abs_one] using hw)
  have hdiff : 0 < 1 - w^2 := sub_pos.mpr (by simpa only [one_pow] using hsq)
  have hpow : (1 + w^2) ^ (p / 2) = (1 + w^2) ^ (p / 2 - 1) * (1 + w^2) := by
    rw [Real.rpow_sub_one hbase.ne', div_mul_cancel₀ _ hbase.ne']
  calc
    0 < (p * ε * (1 + w^2) ^ (p / 2 - 1)) * (1 - w^2) :=
      mul_pos (mul_pos (mul_pos hp he) (Real.rpow_pos_of_pos hbase _)) hdiff
    _ = _ := by
      dsimp only [d]
      rw [hpow]
      ring

end Paper1
