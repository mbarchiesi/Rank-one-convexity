import Paper1.Statements
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Scalar limit of a periodic test and the midpoint criterion on the real line.
Use dominated convergence on two half intervals. For the second lemma maximize
the continuous gap from a chord and apply the midpoint inequality with one
endpoint fixed. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Interval
namespace Paper1

private theorem wave_interval {g : ℝ → ℝ} (hg : Continuous g) {v : ℕ → ℝ → ℝ}
    (hc : ∀ n, Continuous (v n)) {M a b c : ℝ}
    (hbound : ∀ n t, ‖g (v n t)‖ ≤ M) (hab : a ≤ b)
    (hv : ∀ t ∈ Ioo a b, Tendsto (fun n ↦ v n t) atTop (𝓝 c)) :
    Tendsto (fun n ↦ ∫ t in a..b, g (v n t)) atTop (𝓝 ((b - a) * g c)) := by
  have hDCT : Tendsto (fun n ↦ ∫ t in Ioo a b, g (v n t)) atTop
      (𝓝 (∫ _t in Ioo a b, g c)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ M)
      (fun n ↦ (hg.comp (hc n)).aestronglyMeasurable) ?_ ?_ ?_
    · exact integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top)
    · exact fun n ↦ Eventually.of_forall (hbound n)
    · exact (ae_restrict_mem measurableSet_Ioo).mono fun t ht ↦ (hg.tendsto c).comp (hv t ht)
  simp only [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo]
  simpa only [setIntegral_const, Real.volume_real_Ioo_of_le hab, smul_eq_mul] using hDCT

theorem wave_limit {g : ℝ → ℝ} (hg : Continuous g) {v : ℕ → ℝ → ℝ}
    (hc : ∀ n, Continuous (v n)) (hb : ∀ n t, |v n t| ≤ 1)
    (h₁ : ∀ t ∈ Ioo (0 : ℝ) (1/2), Tendsto (fun n ↦ v n t) atTop (𝓝 1))
    (h₂ : ∀ t ∈ Ioo (1/2 : ℝ) 1, Tendsto (fun n ↦ v n t) atTop (𝓝 (-1))) :
    Tendsto (fun n ↦ ∫ t in Icc (0 : ℝ) 1, g (v n t)) atTop (𝓝 ((g 1 + g (-1)) / 2)) := by
  have hgNorm : Continuous (fun t ↦ ‖g t‖) := hg.norm
  obtain ⟨z, _, hz⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (-1 : ℝ) 1).Nonempty from ⟨0, by norm_num⟩) hgNorm.continuousOn
  have hbound (n : ℕ) (t : ℝ) : ‖g (v n t)‖ ≤ ‖g z‖ :=
    isMaxOn_iff.mp hz (v n t) (abs_le.mp (hb n t))
  have hleft := wave_interval hg hc hbound (by norm_num : (0 : ℝ) ≤ 1 / 2) h₁
  have hright := wave_interval hg hc hbound (by norm_num : (1 / 2 : ℝ) ≤ 1) h₂
  have hlimit := hleft.add hright
  have htarget : (1 / 2 - 0) * g 1 + (1 - 1 / 2) * g (-1) = (g 1 + g (-1)) / 2 := by
    ring
  rw [htarget] at hlimit
  refine Tendsto.congr (fun n ↦ ?_) hlimit
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le
    (by norm_num : (0 : ℝ) ≤ 1)]
  have hcont : Continuous (fun t ↦ g (v n t)) := hg.comp (hc n)
  exact intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable 0 (1 / 2)) (hcont.intervalIntegrable (1 / 2) 1)

theorem line_convex_of_midpoint {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ x y : ℝ, g ((x + y)/2) ≤ (g x + g y)/2) :
    ConvexOn ℝ univ g := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let p (t : ℝ) : ℝ := (1 - t) * x + t * y
  let gap (t : ℝ) : ℝ := g (p t) - ((1 - t) * g x + t * g y)
  have hgap : Continuous gap := by
    dsimp [gap, p]
    fun_prop
  have hzero : gap 0 = 0 := by simp [gap, p]
  have hone : gap 1 = 0 := by simp [gap, p]
  have hmid (u v : ℝ) : gap ((u + v) / 2) ≤ (gap u + gap v) / 2 := by
    have hp : p ((u + v) / 2) = (p u + p v) / 2 := by
      dsimp [p]
      ring
    dsimp only [gap]
    rw [hp]
    linarith only [h (p u) (p v)]
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : ℝ) 1).Nonempty from ⟨0, by simp⟩) hgap.continuousOn
  have hle (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : gap t ≤ gap m :=
    isMaxOn_iff.mp hmax t ht
  have hmax0 : gap m ≤ 0 := by
    rcases le_or_gt m (1 / 2) with hleft | hright
    · have hq : 2 * m ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hm.1], by linarith⟩
      have hh := hmid 0 (2 * m)
      rw [hzero, show (0 + 2 * m) / 2 = m by ring] at hh
      linarith [hle _ hq]
    · have hq : 2 * m - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hm.2]⟩
      have hh := hmid (2 * m - 1) 1
      rw [hone, show (2 * m - 1 + 1) / 2 = m by ring] at hh
      linarith [hle _ hq]
  have hb' : b ∈ Icc (0 : ℝ) 1 := ⟨hb, by linarith⟩
  have hbGap := (hle _ hb').trans hmax0
  have ha' : 1 - b = a := by linarith
  simpa only [gap, p, ha', sub_nonpos, smul_eq_mul] using hbGap

end Paper1
