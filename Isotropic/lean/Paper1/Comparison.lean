import Paper1.SecondTangent
import Paper1.LeftComparison
import Paper1.MiddleComparison
import Paper1.RayComparison

/-! Comparison up to the second positive root, with the continued profile.
The hypotheses isolate the strict rank-one property, the scalar support
conditions and the chosen normalized point of contact. -/

noncomputable section
open Set
namespace Paper1

theorem comparison_under_contacts {p a b l z : ℝ} {F : Mat → ℝ} {g : ℝ → ℝ}
    (hp : 1 < p) (hr : StrictRankOne F)
    (hrep : ∀ A : Mat, F A = (s A + t A) ^ p * g ((s A - t A) / (s A + t A)))
    (hc : ContinuousOn g (Icc (-1) 1)) (hcv : StrictConvexOn ℝ (Icc (-1) 1) g)
    (hend : ∀ y ∈ Icc (-1 : ℝ) 1, g 1 + (y - 1) * (p * g 1 / 2) ≤ g y)
    (hbe : ∀ w q : ℝ, |w| < 1 → (∀ y ∈ Icc (-1 : ℝ) 1, g w + (y - w) * q ≤ g y) →
      0 < p * g w - 2 * w * q)
    (hz : |z| < 1) (hs : ∀ y ∈ Icc (-1 : ℝ) 1, g z + (y - z) * (b + l) ≤ g y)
    (ha : g z = supportPlane a b l 1 z)
    (hg : p * g z = b * (1 + z) + 2 * l * z)
    (hneg : g z + ((p - 2) / p - z) * (b + l) < 0) :
    ∃ m z' r R C : ℝ, b + l < -m ∧ 0 < m * (p - 2) ∧ z ≤ z' ∧ z' < (p - 2) / p ∧
      g z' = m * ((p - 2) / p - z') ∧
      0 < r ∧ r < 1 ∧ 1 < R ∧ comparisonH p b l m r = 0 ∧ comparisonH p b l m R = 0 ∧
      0 < deriv (comparisonH p b l m) R ∧
      (∀ u v : ℝ, |v| ≤ u → u ≤ R → supportPlane a b l u v ≤ liftProfile p (continued p m z' g) u v) ∧
      (∀ u v : ℝ, |v| ≤ u → ray p m u v ≤ liftProfile p (continued p m z' g) u v ∧
        liftProfile p (continued p m z' g) u v ≤ liftProfile p g u v) ∧
      0 < C ∧ ∀ v : ℝ, ray p m R v - supportPlane a b l R v = C := by
  obtain ⟨w, γ, ht⟩ := exists_tilted hc hcv
  obtain ⟨hz0, hz1⟩ := abs_lt.mp hz
  have hw : w (b + l) = z := ht.of_support ⟨hz0.le, hz1.le⟩ hs
  have hb : 0 < b := by
    have hh : 0 < b * (1 - z) := by linarith only [hg, hbe z (b + l) hz hs]
    exact pos_of_mul_pos_left hh (sub_nonneg.mpr hz1.le)
  have hn : γ (b + l) + (p - 2) / p * (b + l) < 0 := by
    rw [ht.value, hw]
    linarith only [hneg]
  have hw0 : -1 < w (b + l) := by rwa [hw]
  have hw1 : w (b + l) < 1 := by rwa [hw]
  obtain ⟨m, hm, hstar, hwstar, hmp⟩ := ht.second_tangent hp hw0 hw1 hn hend hbe
  have hj : b + (p - 2) * (b + l) < 0 := by
    have hp0 := zero_lt_one.trans hp
    field_simp at hneg
    have hh : (1 - z) * (b + (p - 2) * (b + l)) < 0 := by linarith only [hg, hneg]
    exact neg_of_mul_neg_right hh (sub_nonneg.mpr hz1.le)
  obtain ⟨r, R, hr0, hr1, hR, h0, h0', hH, hL, _, hd⟩ :=
    comparison_roots hp hb hmp hj hm
  have hcontact : γ (b + l) = a + b := by
    rw [ht.value, hw, ha, supportPlane]
    ring
  obtain ⟨hK, hpos⟩ := ht.compare_between_roots hr hrep hp hb hr0 hr1 hR hH
    hstar hwstar hw0 hcontact (by rwa [hw])
  have hrR := hr1.trans hR
  have hKr := hpos r ⟨le_rfl, hrR.le⟩ hr1.ne
  have hKR := hpos R ⟨hrR.le, le_rfl⟩ hR.ne'
  have hR0 := zero_lt_one.trans hR
  have hleft : supportPlane a b l r r < ray p m r r := by
    rw [← sub_pos, root_gap hp hr0 hstar h0]
    exact hKr
  refine ⟨m, w (-m), r, R, radialGap p a b l γ R, hm, hmp, hw ▸ ht.monotone hm.le, hwstar,
    ?_, hr0, hr1, hR, h0, h0', hd, ?_, fun _ _ hv ↦ ht.sandwich hp hv hstar,
    hKR, fun v ↦ root_gap hp hR0 hstar h0' v⟩
  · rw [ht.value] at hstar
    linarith only [hstar]
  intro u v hv hu
  rcases lt_or_ge u r with h | h
  · have hlt := before_first_root hp hr0 hL hleft u ⟨(abs_nonneg v).trans hv, h⟩ v
      ((le_abs_self v).trans hv)
    exact hlt.le.trans (ht.sandwich hp hv hstar).1
  have hnon : 0 ≤ radialGap p a b l γ u := by
    by_cases he : u = 1
    · rw [he, hK]
    exact (hpos u ⟨h, hu⟩ he).le
  have hH' : comparisonH p b l m u ≤ 0 := by
    rcases h.eq_or_lt with he | h'
    · rw [← he, h0]
    rcases hu.eq_or_lt with he | hu'
    · rw [he, h0']
    exact (hH u ⟨h', hu'⟩).le
  exact (le_add_of_nonneg_right hnon).trans (ht.middle_bound hp (hr0.trans_le h) hv hstar hH')

end Paper1
