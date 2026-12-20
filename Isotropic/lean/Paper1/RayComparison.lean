import Paper1.SupportDefs

/-! The affine line of slope -m touching the profile at w(-m) is a global
minorant by the tilted minimum. Use it to compare the continued profile.
At either root q(u) = -m by radialTilt_mul, so ray_difference reduces to
the radial gap for every v. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem Tilted.sandwich {g w γ : ℝ → ℝ} (ht : Tilted g w γ)
    {p m u v : ℝ} (hp : 1 < p) (hv : |v| ≤ u)
    (hstar : γ (-m) + (p - 2) / p * (-m) = 0) :
    ray p m u v ≤ liftProfile p (continued p m (w (-m)) g) u v ∧
      liftProfile p (continued p m (w (-m)) g) u v ≤ liftProfile p g u v := by
  have hu₀ : 0 ≤ u := (abs_nonneg v).trans hv
  rcases hu₀.eq_or_lt with hzero | hu
  · subst u
    simp [ray, liftProfile, Real.zero_rpow (zero_lt_one.trans hp).ne']
  have hz : v / u ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rwa [abs_div, abs_of_pos hu, div_le_iff₀ hu, one_mul]
  have hline : m * ((p - 2) / p - v / u) ≤ g (v / u) := by
    nlinarith only [ht.lower (-m) (v / u) hz, hstar]
  have hmul := mul_le_mul_of_nonneg_left hline (Real.rpow_nonneg hu.le p)
  have hray : ray p m u v = u ^ p * (m * ((p - 2) / p - v / u)) := by
    unfold ray
    ring
  simp only [hray, liftProfile, continued]
  split
  · exact ⟨hmul, le_rfl⟩
  · exact ⟨le_rfl, hmul⟩

theorem root_gap {γ : ℝ → ℝ} {p a b l m u : ℝ} (hp : 1 < p) (hu : 0 < u)
    (hstar : γ (-m) + (p - 2) / p * (-m) = 0) (hH : comparisonH p b l m u = 0)
    (v : ℝ) :
    ray p m u v - supportPlane a b l u v = radialGap p a b l γ u := by
  have htilt : radialTilt p b l u = -m := by
    apply mul_right_cancel₀ (Real.rpow_pos_of_pos hu (p - 1)).ne'
    rw [radialTilt_mul hu]
    unfold comparisonH at hH
    nlinarith only [hH]
  have hγ : γ (-m) = m * ((p - 2) / p) := by
    nlinarith only [hstar]
  rw [ray_difference hp hu.le, hH, zero_mul, sub_zero, radialGap, htilt, hγ]
  ring

end Paper1
