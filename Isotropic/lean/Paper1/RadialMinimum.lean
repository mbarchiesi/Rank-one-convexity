import Paper1.ComparisonSetup
import Paper1.LocalComparison

/-! Scale a stationary radius to one. The local comparison gives a two-sided
strict minimum at interior contacts and a sufficient left inequality on the edge. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

theorem radialTilt_continuousAt {p b l u : ℝ} (hu : 0 < u) :
    ContinuousAt (radialTilt p b l) u := by
  have hn : ContinuousAt (fun v : ℝ ↦ (b + l * v) * v) u :=
    (continuousAt_const.add (continuousAt_const.mul continuousAt_id)).mul continuousAt_id
  exact hn.div (Real.continuousAt_rpow_const u p (Or.inl hu.ne'))
    (Real.rpow_pos_of_pos hu p).ne'

namespace Tilted
variable {g w γ : ℝ → ℝ} (ht : Tilted g w γ)
include ht

theorem gap_scaled {p a b l u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    let x := v / u
    let y := x * w (radialTilt p b l v)
    radialGap p a b l γ v =
      u ^ p * planeGap p (b / u ^ (p - 1)) (l * u / u ^ (p - 1)) g x y - a := by
  have hp := Real.rpow_pos_of_pos hu p
  have hx := div_pos hv hu
  dsimp only
  rw [ht.gap_eq hv, planeGap, mul_div_cancel_left₀ _ hx.ne',
    Real.div_rpow hv.le hu.le, Real.rpow_sub_one hu.ne']
  field_simp
  ring

theorem critical_local {F : Mat → ℝ} {p a b l u : ℝ} (hr : StrictRankOne F)
    (hrep : ∀ A : Mat, F A = (s A + t A) ^ p * g ((s A - t A) / (s A + t A)))
    (hp : 1 < p) (hb : 0 < b) (hu : 0 < u)
    (hw : w (radialTilt p b l u) < 1)
    (hs : deriv (radialGap p a b l γ) u = 0)
    (hneg : γ (radialTilt p b l u) + (p - 2) / p * radialTilt p b l u < 0) :
    ∀ᶠ v in 𝓝[≠] u, (-1 < w (radialTilt p b l u) ∨ v < u) →
      radialGap p a b l γ u < radialGap p a b l γ v := by
  let Q := radialTilt p b l
  let z := w (Q u)
  let c := u ^ (p - 1)
  have hc : 0 < c := Real.rpow_pos_of_pos hu _
  have hq : Q u = b / c + l * u / c := by
    rw [← add_div, eq_div_iff hc.ne']
    exact radialTilt_mul hu
  have hsg := ht.stationary_sign hp hu hs hneg
  have hj : b / c + (p - 2) * Q u < 0 := by
    rw [hq]
    field_simp
    linarith
  have hd := (ht.gap_derivative (p := p) (a := a) (b := b) (l := l) hu).deriv
  rw [hs] at hd
  change 0 = p * c * g z - b * (1 + z) - 2 * l * u * z at hd
  have hg : p * g z = b / c * (1 + z) + 2 * (l * u / c) * z := by
    field_simp
    linarith
  have hlow (y : ℝ) (hy : y ∈ Icc (-1 : ℝ) 1) :
      g z + (y - z) * Q u ≤ g y := by
    have hh := ht.lower (Q u) y hy
    rw [ht.value] at hh
    unfold z
    linarith
  have hg' := local_gain hr hrep hp (div_pos hb hc) hw hq hg hj hlow
  have hx : Tendsto (fun v : ℝ ↦ v / u) (𝓝 u) (𝓝 1) := by
    simpa only [id_eq, div_self hu.ne'] using (tendsto_id (α := ℝ) (x := 𝓝 u)).div_const u
  have hx' : Tendsto (fun v : ℝ ↦ v / u) (𝓝[≠] u) (𝓝[≠] 1) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hx.mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv
    exact fun he ↦ hv ((div_eq_one_iff_eq hu.ne').mp he)
  have hwc : Tendsto (fun v ↦ w (Q v)) (𝓝 u) (𝓝 z) :=
    (ht.continuous.tendsto _).comp (radialTilt_continuousAt hu (p := p) (b := b) (l := l))
  have hy : ∀ᶠ v in 𝓝 u, v / u * w (Q v) < 1 :=
    (hx.mul hwc).eventually (gt_mem_nhds (by simpa only [one_mul] using hw))
  filter_upwards [hx'.eventually hg', mem_nhdsWithin_of_mem_nhds hy,
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hu)] with v hlocal hy1 hv
  intro hside
  have hv' : 0 < v := hv
  have hxy : |v / u * w (Q v)| ≤ v / u := by
    rw [abs_mul, abs_of_pos (div_pos hv' hu)]
    exact mul_le_of_le_one_right (div_pos hv' hu).le (abs_le.mpr (ht.mem _))
  have hi := hlocal _ hy1 hxy (hside.imp_right (fun h ↦ (div_lt_one hu).mpr h))
  rw [ht.gap_scaled hu hu, ht.gap_scaled hu hv', div_self hu.ne', one_mul]
  exact sub_lt_sub_right (mul_lt_mul_of_pos_left hi (Real.rpow_pos_of_pos hu p)) a


theorem compare_between_roots {F : Mat → ℝ} {p a b l m r R : ℝ} (hr : StrictRankOne F)
    (hrep : ∀ A : Mat, F A = (s A + t A) ^ p * g ((s A - t A) / (s A + t A)))
    (hp : 1 < p) (hb : 0 < b)
    (hr0 : 0 < r) (hr1 : r < 1) (hR : 1 < R)
    (hH : ∀ u ∈ Ioo r R, comparisonH p b l m u < 0)
    (hstar : γ (-m) + (p - 2) / p * (-m) = 0)
    (hwstar : w (-m) < (p - 2) / p)
    (hw0 : -1 < w (b + l)) (ha : γ (b + l) = a + b)
    (hg : p * g (w (b + l)) = b * (1 + w (b + l)) + 2 * l * w (b + l)) :
    radialGap p a b l γ 1 = 0 ∧
      ∀ u ∈ Icc r R, u ≠ 1 → 0 < radialGap p a b l γ u := by
  let K := radialGap p a b l γ
  let Q := radialTilt p b l
  have hQ : Q 1 = b + l := by simp [Q, radialTilt]
  have hK : K 1 = 0 := by
    change (1 : ℝ) ^ p * γ (Q 1) - a - b * 1 = 0
    rw [hQ, ha, Real.one_rpow]
    ring
  have hD : deriv K 1 = 0 := by
    unfold K
    rw [(ht.gap_derivative (p := p) (a := a) (b := b) (l := l)
      (zero_lt_one : (0 : ℝ) < 1)).deriv]
    simp only [radialTilt, mul_one, Real.one_rpow, div_one]
    linarith
  have hc : ContinuousOn K (Icc r R) := by
    intro u hu
    exact (ht.gap_derivative (p := p) (a := a) (b := b) (l := l)
      (hr0.trans_le hu.1)).continuousAt.continuousWithinAt
  have hgain (u : ℝ) (hu : u ∈ Ioo r R) (hd : deriv K u = 0) :
      ∀ᶠ v in 𝓝[≠] u, (-1 < w (Q u) ∨ v < u) → K u < K v := by
    have hu0 := hr0.trans hu.1
    have hq : Q u < -m := (radialTilt_lt hu0).mpr (hH u hu)
    have hκ : (p - 2) / p < 1 := (div_lt_one (zero_lt_one.trans hp)).mpr (by linarith)
    have hw := (ht.monotone hq.le).trans_lt (hwstar.trans hκ)
    apply ht.critical_local hr hrep hp hb hu0 hw hd
    change γ (Q u) + (p - 2) / p * Q u < 0
    linarith only [ht.upper (-m) (Q u), hstar,
      mul_neg_of_neg_of_pos (sub_neg.mpr hq) (sub_pos.mpr hwstar)]
  refine ⟨hK, ?_⟩
  have hmin : ∀ᶠ u in 𝓝[≠] (1 : ℝ), K 1 < K u := by
    have hw : -1 < w (Q 1) := by rwa [hQ]
    exact (hgain 1 ⟨hr1, hR⟩ hD).mono fun _ hv ↦ hv (Or.inl hw)
  have hall := radial_strict_min hr1 hR hc hmin (by
    intro u hu hd
    filter_upwards [(hgain u hu hd).filter_mono (nhdsLT_le_nhdsNE u),
      self_mem_nhdsWithin] with v hv hvu
    exact hv (Or.inr hvu))
  rw [hK] at hall
  exact hall


end Tilted
end Paper1
