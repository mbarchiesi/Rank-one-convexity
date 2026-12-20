import Paper1.RadialMinimum

/-! A second supporting line without smoothness of the profile.
The endpoint line through (κ,0) has contact at 1. The derivative of the
dual value there makes the tilted height positive immediately on the left. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem Tilted.second_tangent {g w γ : ℝ → ℝ} (ht : Tilted g w γ)
    {p q : ℝ} (hp : 1 < p) (hw : -1 < w q) (hw' : w q < 1)
    (hneg : γ q + (p - 2) / p * q < 0)
    (hend : ∀ y ∈ Icc (-1 : ℝ) 1, g 1 + (y - 1) * (p * g 1 / 2) ≤ g y)
    (hbe : ∀ z d : ℝ, |z| < 1 → (∀ y ∈ Icc (-1 : ℝ) 1, g z + (y - z) * d ≤ g y) →
      0 < p * g z - 2 * z * d) :
    ∃ m : ℝ, q < -m ∧ γ (-m) + (p - 2) / p * (-m) = 0 ∧
      w (-m) < (p - 2) / p ∧ 0 < m * (p - 2) := by
  let k := (p - 2) / p
  let e := p * g 1 / 2
  let f (d : ℝ) := γ d + k * d
  have hp0 := zero_lt_one.trans hp
  have hk : k < 1 := (div_lt_one hp0).mpr (by linarith)
  have he : w e = 1 := ht.of_support (by norm_num) hend
  have hqe : q < e := lt_of_not_ge fun h ↦ (not_le_of_gt hw') (he ▸ ht.monotone h)
  have hzero : f e = 0 := by
    unfold f
    rw [ht.value, he]
    dsimp only [k, e]
    field_simp
    ring
  have hd : HasDerivAt f (-1 + k) e := by
    have d := (ht.derivative e).add ((hasDerivAt_id' e).const_mul k)
    rw [he, mul_one] at d
    exact d
  have hlt := sign_of_negative_derivative hzero hd (by linarith)
  have hleft : ∀ᶠ d in 𝓝[<] e, d < e := self_mem_nhdsWithin
  have hright : ∀ᶠ d in 𝓝[<] e, q < d := nhdsWithin_le_nhds (Ioi_mem_nhds hqe)
  obtain ⟨d, ⟨hde, hqd⟩, hdf⟩ :=
    ((hleft.and hright).and (hlt.filter_mono (nhdsLT_le_nhdsNE e))).exists
  have hpos : 0 < f d := pos_of_mul_neg_right hdf (sub_nonpos.mpr hde.le)
  obtain ⟨z, hz, heq, hwz, _⟩ := tilt_crossing ht.continuous ht.upper hqd hneg hpos
  have hz1 : w z < 1 := hwz.trans hk
  have hz0 := hw.trans_le (ht.monotone hz.1.le)
  have hstrict := hbe (w z) z (abs_lt.mpr ⟨hz0, hz1⟩) (by
    intro y hy
    have h := ht.lower z y hy
    rw [ht.value] at h
    linarith)
  refine ⟨-z, ?_⟩
  rw [neg_neg]
  refine ⟨hz.1, heq, hwz, ?_⟩
  rw [ht.value] at heq
  field_simp at heq
  have ht' : 0 < -z * (p - 2) * (1 - w z) := by linarith only [hstrict, heq]
  exact pos_of_mul_pos_left ht' (sub_nonneg.mpr hz1.le)

end Paper1
