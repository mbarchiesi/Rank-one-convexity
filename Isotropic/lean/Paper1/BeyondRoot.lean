import Paper1.ContactDefs
import Paper1.Moduli
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Global plane bound beyond the larger zero (alternative proof in §5).
Write k=(p-2)/p. N(u,ku) has value and derivative at 1 negative and
quadratic coefficient negative. For v≥ku use the negative slope of N.
For v≤ku use that N minus the ray has slope H≥0 via ray_difference.
Use convexity from comparison_shape and H(1)<0 to show H(u)≥0 beyond R. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem beyond_root {p a b l m R u v : ℝ} (hp : 2 < p) (hb : 0 < b)
    (hj : b + (p - 2) * (b + l) < 0) (hn : supportPlane a b l 1 ((p - 2) / p) < 0)
    (hm : 0 < m * (p - 2)) (h₁ : b + l < -m) (hR : 1 < R)
    (hz : comparisonH p b l m R = 0) (hu : R ≤ u) :
    supportPlane a b l u v ≤ max (ray p m u v) 0 := by
  have hp0 : 0 < p := by linarith
  have hp1 : 1 < p := by linarith
  have hu1 : 1 < u := hR.trans_le hu
  have hu0 : 0 < u := zero_lt_one.trans hu1
  let k := (p - 2) / p
  have hk : 0 < k := div_pos (sub_pos.mpr hp) hp0
  have hm0 : 0 < m := pos_of_mul_pos_left hm (sub_nonneg.mpr hp.le)
  have hbl : b + l < 0 := h₁.trans (neg_lt_zero.mpr hm0)
  have hl : l < 0 := by linarith only [hbl, hb]
  have hcoef : b * (1 + k) + 2 * l * k < 0 := by
    have he : b * (1 + k) + 2 * l * k = (2 / p) * (b + (p - 2) * (b + l)) := by
      dsimp only [k]
      field_simp [hp0.ne']
      ring
    rw [he]
    exact mul_neg_of_pos_of_neg (div_pos (by norm_num) hp0) hj
  have hNk : supportPlane a b l u (k * u) < 0 := by
    have he : supportPlane a b l u (k * u) = supportPlane a b l 1 k +
        (b * (1 + k) + 2 * l * k) * (u - 1) + (l * k) * (u - 1)^2 := by
      unfold supportPlane
      ring
    rw [he]
    have hlin := mul_nonpos_of_nonpos_of_nonneg hcoef.le (sub_nonneg.mpr hu1.le)
    have hquad := mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg hl.le hk.le) (sq_nonneg (u - 1))
    have hbase : supportPlane a b l 1 k < 0 := hn
    linarith only [hbase, hlin, hquad]
  rcases le_total (k * u) v with hv | hv
  · have hslope : b + l * u ≤ 0 := by
      have h := mul_nonpos_of_nonpos_of_nonneg hl.le (sub_nonneg.mpr hu1.le)
      linarith only [hbl, h]
    have hNv : supportPlane a b l u v ≤ 0 := by
      have he : supportPlane a b l u v =
          supportPlane a b l u (k * u) + (b + l * u) * (v - k * u) := by
        unfold supportPlane
        ring
      rw [he]
      have h := mul_nonpos_of_nonpos_of_nonneg hslope (sub_nonneg.mpr hv)
      linarith only [hNk, h]
    exact hNv.trans (le_max_right _ _)
  · have hH1 : comparisonH p b l m 1 < 0 := by
      simp only [comparisonH, mul_one, Real.one_rpow]
      linarith only [h₁]
    obtain ⟨_, hshape, _, _⟩ := comparison_shape (l := l) hp1 hb hm
      (fun h ↦ (not_lt_of_ge hp.le h).elim)
    have hc : ConvexOn ℝ (Ici 0) (comparisonH p b l m) := hshape.convexOn
    have hHu : 0 ≤ comparisonH p b l m u := by
      rcases eq_or_lt_of_le hu with hru | hru
      · simp only [← hru, hz, le_refl]
      have h := hc.secant_mono_aux1
        (show (1 : ℝ) ∈ Ici 0 from (zero_le_one : (0 : ℝ) ≤ 1))
        (show u ∈ Ici 0 from hu0.le) hR hru
      rw [hz, mul_zero] at h
      have hneg := mul_neg_of_pos_of_neg (sub_pos.mpr hru) hH1
      have hpos : 0 < (R - 1) * comparisonH p b l m u := by linarith only [h, hneg]
      exact (pos_of_mul_pos_right hpos (sub_nonneg.mpr hR.le)).le
    have hray : ray p m u (k * u) = 0 := by
      rw [ray, mul_div_cancel_right₀ _ hu0.ne']
      change m * u ^ p * (k - k) = 0
      rw [sub_self, mul_zero]
    have hle : supportPlane a b l u v ≤ ray p m u v := by
      have h := mul_le_mul_of_nonneg_left hv hHu
      linarith only [hNk, h, hray, ray_difference hp1 hu0.le a b l m v,
        ray_difference hp1 hu0.le a b l m (k * u)]
    exact hle.trans (le_max_left _ _)

end Paper1
