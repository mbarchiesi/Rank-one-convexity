import Paper1.Opposite
import Paper1.TangentPath
import Paper1.SpectralPath
import Paper1.Stationary

/-! Strict comparison in normalized coordinates. The segment may pass
through nonsmooth points. Only its lower tangent is differentiated. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

def StrictRankOne (F : Mat → ℝ) : Prop :=
  ∀ A H : Mat, H.det = 0 → H ≠ 0 → StrictConvexOn ℝ univ (fun r : ℝ ↦ F (A + r • H))

def planeGap (p b l : ℝ) (g : ℝ → ℝ) (x y : ℝ) :=
  x ^ p * g (y / x) - b * (x + y) - l * x * y

private theorem strict_sub_affine {f v : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    {c d : ℝ} (h : ∀ r ∈ Icc (0 : ℝ) 1, v r = f r - (c + d * r)) :
    StrictConvexOn ℝ (Icc 0 1) v := by
  refine ⟨convex_Icc 0 1, ?_⟩
  intro x hx y hy hxy a b ha hb hab
  have hmid := (convex_Icc (0 : ℝ) 1) hx hy ha.le hb.le hab
  rw [h _ hmid, h x hx, h y hy]
  have hi := hf.2 (mem_univ _) (mem_univ _) hxy ha hb hab
  simp only [smul_eq_mul] at hi ⊢
  linarith only [hi, congrArg (fun z ↦ c * z) hab]

private theorem at_contact (p b l w q : ℝ) (g : ℝ → ℝ) :
    tangentGap p b l w (g w) q 1 w = planeGap p b l g 1 w := by
  simp only [planeGap, tangentGap, Real.one_rpow, div_one]
  ring

theorem concordant_gain {p b l w q x y : ℝ} {F : Mat → ℝ} {g : ℝ → ℝ}
    (hr : StrictRankOne F)
    (hrep : ∀ A : Mat, F A = (s A + t A) ^ p * g ((s A - t A) / (s A + t A)))
    (hw : -1 < w) (hw' : w < 1) (hq : q = b + l)
    (hg : p * g w = b * (1 + w) + 2 * l * w)
    (hs : ∀ z ∈ Icc (-1 : ℝ) 1, g w + (z - w) * q ≤ g z)
    (hx : w < x) (hy : y < 1) (hxy : |y| ≤ x) (hpos : 0 < (x - 1) * (y - w)) :
    planeGap p b l g 1 w < planeGap p b l g x y := by
  let A : Mat := !![1, 0; 0, w]
  obtain ⟨H, hdet, hne, hX0, hY0, hX1, hY1, hdX, hdY, hpath⟩ :=
    spectral_path hw hw' hx hy hxy hpos
  let M := fun r : ℝ ↦ A + r • H
  let X := fun r ↦ s (M r) + t (M r)
  let Y := fun r ↦ s (M r) - t (M r)
  let v := fun r ↦ planeGap p b l g (X r) (Y r)
  have hc : StrictConvexOn ℝ (Icc 0 1) v := by
    refine strict_sub_affine (hr A H hdet hne)
      (c := b * (1 + w) + l * w) (d := b * (x + y - (1 + w)) + l * (x * y - w)) ?_
    intro r hrr
    obtain ⟨htr, hde⟩ := hpath r hrr
    change X r + Y r = _ at htr
    change X r * Y r = _ at hde
    rw [hrep]
    change planeGap p b l g (X r) (Y r) = (X r) ^ p * g (Y r / X r) - _
    rw [planeGap, mul_assoc l, htr, hde]
    ring
  have hT := tangent_stationary hq hg (X := X) (Y := Y) hdX hdY hX0 hY0
  have ht : tangentGap p b l w (g w) q (X 0) (Y 0) = v 0 := by
    change X 0 = 1 at hX0
    change Y 0 = w at hY0
    unfold v
    rw [hX0, hY0, at_contact]
  have hx0 : 0 < X 0 := lt_of_lt_of_eq zero_lt_one hX0.symm
  have hcont : ContinuousAt X 0 := hdX.continuousAt
  have hlim : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < X r :=
    (hcont.eventually (lt_mem_nhds hx0)).filter_mono nhdsWithin_le_nhds
  have hgain : v 0 < v 1 := by
    refine strict_gain_of_minorant hc ht hT ?_
    filter_upwards [hlim] with r hxr
    have hu : |Y r| ≤ X r := by
      have hs' : 0 ≤ s (M r) := by unfold s; positivity
      have ht' : 0 ≤ t (M r) := by unfold t; positivity
      unfold X Y
      rw [abs_le]
      constructor <;> linarith
    exact tangent_lower hxr hu hs
  change X 0 = 1 at hX0
  change Y 0 = w at hY0
  change X 1 = x at hX1
  change Y 1 = y at hY1
  unfold v at hgain
  rwa [hX0, hY0, hX1, hY1] at hgain

theorem local_gain {p b l w q : ℝ} {F : Mat → ℝ} {g : ℝ → ℝ}
    (hr : StrictRankOne F)
    (hrep : ∀ A : Mat, F A = (s A + t A) ^ p * g ((s A - t A) / (s A + t A)))
    (hp : 1 < p) (hb : 0 < b) (hw' : w < 1)
    (hq : q = b + l) (hg : p * g w = b * (1 + w) + 2 * l * w)
    (hj : b + (p - 2) * q < 0)
    (hs : ∀ z ∈ Icc (-1 : ℝ) 1, g w + (z - w) * q ≤ g z) :
    ∀ᶠ x in 𝓝[≠] (1 : ℝ), ∀ y : ℝ, y < 1 → |y| ≤ x → (-1 < w ∨ x < 1) →
      planeGap p b l g 1 w < planeGap p b l g x y := by
  have he := opposite_gain hp hb hw' hq hg hj
  filter_upwards [he, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hw'),
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds (zero_lt_one : (0 : ℝ) < 1))] with x hx hxw hx0
  intro y hy hxy hside
  rcases le_or_gt ((x - 1) * (y - w)) 0 with hn | hn
  · rw [← at_contact p b l w q g]
    exact (hx y hn).trans_le (tangent_lower hx0 hxy hs)
  · have hw0 : -1 < w := by
      rcases hside with ht | ht
      · exact ht
      by_contra! h
      have hyw : 0 ≤ y - w := by linarith [(abs_le.mp hxy).1]
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ht.le) hyw)) hn
    exact concordant_gain hr hrep hw0 hw' hq hg hs hxw hy hxy hn

end Paper1
