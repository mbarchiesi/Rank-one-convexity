import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Order.Compact

/-! Unique minimizers of a continuous strictly convex profile on the closed interval
under a linear tilt. Compactness gives existence. For continuity, the graph is closed
and the range is in a compact set. Alternatively bound the gap on the compact set
outside any neighborhood of the minimizer. Two minimum inequalities give monotonicity. -/

noncomputable section
open Set Filter
open scoped Topology
namespace Paper1

private lemma tilt_change_bound (g : ℝ → ℝ) (q r z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) :
    |(g z - q * z) - (g z - r * z)| ≤ dist r q := by
  rw [show (g z - q * z) - (g z - r * z) = (r - q) * z by ring, abs_mul, Real.dist_eq]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (abs_le.mpr hz) (abs_nonneg (r - q))

theorem tilt_selection {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (-1) 1))
    (hs : StrictConvexOn ℝ (Icc (-1) 1) g) :
    ∃ w : ℝ → ℝ, Continuous w ∧ Monotone w ∧
      ∀ q : ℝ, w q ∈ Icc (-1 : ℝ) 1 ∧
        ∀ z ∈ Icc (-1 : ℝ) 1, z ≠ w q → g (w q) - q * w q < g z - q * z := by
  have hcont (q : ℝ) : ContinuousOn (fun z ↦ g z - q * z) (Icc (-1 : ℝ) 1) :=
    hc.sub (continuous_const.mul continuous_id).continuousOn
  have hconv (q : ℝ) : StrictConvexOn ℝ (Icc (-1 : ℝ) 1) (fun z ↦ g z - q * z) := by
    refine ⟨hs.1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    have h := hs.2 hx hy hxy ha hb hab
    simp only [smul_eq_mul] at h ⊢
    nlinarith only [h]
  have hex (q : ℝ) : ∃ z ∈ Icc (-1 : ℝ) 1,
      IsMinOn (fun y ↦ g y - q * y) (Icc (-1 : ℝ) 1) z :=
    isCompact_Icc.exists_isMinOn ⟨0, by norm_num⟩ (hcont q)
  choose w hw hmin using hex
  have hstrict (q z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) (hne : z ≠ w q) :
      g (w q) - q * w q < g z - q * z := by
    refine lt_of_le_of_ne (hmin q hz) ?_
    intro heq
    have hminz : IsMinOn (fun y ↦ g y - q * y) (Icc (-1 : ℝ) 1) z := by
      intro y hy
      change g z - q * z ≤ g y - q * y
      rw [← heq]
      exact hmin q hy
    exact hne ((hconv q).eq_of_isMinOn hminz (hmin q) hz (hw q))
  refine ⟨w, ?_, ?_, fun q ↦ ⟨hw q, hstrict q⟩⟩
  · rw [Metric.continuous_iff]
    intro q ε hε
    let K := Icc (-1 : ℝ) 1 \ Metric.ball (w q) ε
    have hK : IsCompact K := isCompact_Icc.diff Metric.isOpen_ball
    have hsub : K ⊆ Icc (-1 : ℝ) 1 := fun _ hz ↦ hz.1
    obtain ⟨m, hm, hbound⟩ := hK.exists_forall_le' ((hcont q).mono hsub)
      (a := g (w q) - q * w q) fun z hz ↦
        hstrict q z (hsub hz) fun heq ↦ hz.2 (heq.symm ▸ Metric.mem_ball_self hε)
    refine ⟨(m - (g (w q) - q * w q)) / 2, by linarith only [hm], ?_⟩
    intro r hr
    by_contra hn
    have hwK : w r ∈ K := ⟨hw r, hn⟩
    have hbound' := hbound (w r) hwK
    have hmin' := hmin r (hw q)
    have hleft := (abs_le.mp (tilt_change_bound g q r (w r) (hw r))).2
    have hright := (abs_le.mp (tilt_change_bound g q r (w q) (hw q))).1
    dsimp at hbound' hmin'
    linarith only [hbound', hmin', hleft, hright, hr]
  · intro q r hqr
    by_contra! hwr
    have hq := hstrict q (w r) (hw r) (ne_of_lt hwr)
    have hr := hstrict r (w q) (hw q) (ne_of_gt hwr)
    have hprod := mul_nonneg (sub_nonneg.mpr hqr) (sub_nonneg.mpr hwr.le)
    nlinarith only [hq, hr, hprod]

end Paper1
