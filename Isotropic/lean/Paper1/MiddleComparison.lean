import Paper1.SupportDefs

/-! In the interval between the roots, the tilted minimum bounds the
uncontinued profile from below. Beyond the contact w(-m), the continued
profile uses the supporting ray. Its difference to the plane has slope -H,
so the lower bound propagates from v = u*w(-m). Use ray_difference. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem Tilted.middle_bound {g w γ : ℝ → ℝ} (ht : Tilted g w γ)
    {p a b l m u v : ℝ} (hp : 1 < p) (hu : 0 < u) (hv : |v| ≤ u)
    (hstar : γ (-m) + (p - 2) / p * (-m) = 0)
    (hH : comparisonH p b l m u ≤ 0) :
    supportPlane a b l u v + radialGap p a b l γ u ≤
      liftProfile p (continued p m (w (-m)) g) u v := by
  let z := w (-m)
  have hgap (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      radialGap p a b l γ u ≤ u ^ p * g y - supportPlane a b l u (u * y) :=
    ht.gap_le hu hy
  by_cases hz : v / u ≤ z
  · have hmem : v / u ∈ Icc (-1 : ℝ) 1 := by
      rwa [mem_Icc, ← abs_le, abs_div, abs_of_pos hu, div_le_iff₀ hu, one_mul]
    have h := hgap (v / u) hmem
    rw [mul_div_cancel₀ _ hu.ne'] at h
    rw [liftProfile, continued, ite_eq_left hz, add_comm]
    exact le_sub_iff_add_le.mp h
  · have hvalue : γ (-m) = g z - (-m) * z := ht.value (-m)
    have hcontact : g z = m * ((p - 2) / p - z) := by nlinarith only [hvalue, hstar]
    have hray (s : ℝ) : u ^ p * (m * ((p - 2) / p - s / u)) = ray p m u s := by
      unfold ray
      ring
    have hcut : (u * z) / u = z := by rw [mul_comm u z, mul_div_cancel_right₀ _ hu.ne']
    have hboundary : radialGap p a b l γ u ≤ ray p m u (u * z) - supportPlane a b l u (u * z) := by
      rw [← hray, hcut, ← hcontact]
      exact hgap z (ht.mem (-m))
    have horder : u * z ≤ v := by
      have h := (lt_div_iff₀ hu).mp (lt_of_not_ge hz)
      simpa only [mul_comm] using h.le
    have hmono : ray p m u (u * z) - supportPlane a b l u (u * z) ≤
        ray p m u v - supportPlane a b l u v := by
      rw [ray_difference hp hu.le a b l m (u * z), ray_difference hp hu.le a b l m v]
      exact sub_le_sub_left (mul_le_mul_of_nonpos_left horder hH) _
    rw [liftProfile, continued, ite_eq_right hz, hray, add_comm]
    exact le_sub_iff_add_le.mp (hboundary.trans hmono)

end Paper1
