import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Paper1.Wave
import Paper1.Line
import Paper1.Column

/-! Periodic quasiconvexity implies rank-one convexity under right rotations.
Only the one-coordinate tests and continuity are used after rotation. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace Paper1

private theorem qc_mid_column {F : Mat → ℝ} (hc : Continuous F) (hq : MorreyQC F)
    (A : Mat) (a : Plane) :
    F A ≤ (F (A + column a) + F (A - column a)) / 2 := by
  obtain ⟨ψ, hs, hp, hb, h₁, h₂⟩ := smooth_wave
  let g (t : ℝ) := F (A + t • column a)
  have hg : Continuous g := hc.comp (continuous_const.add (continuous_id.smul continuous_const))
  have hd (n : ℕ) : Continuous (deriv (ψ n)) :=
    (hs n).continuous_deriv (by simp)
  have hl := wave_limit hg hd hb h₁ h₂
  have ht : F A ≤ (g 1 + g (-1)) / 2 :=
    ge_of_tendsto hl (Eventually.of_forall fun n ↦ qc_column hc hq A a (ψ n) (hs n) (hp n))
  simpa [g, sub_eq_add_neg] using ht

theorem qc_midpoint {F : Mat → ℝ} (hc : Continuous F) (hi : Isotropic F)
    (hq : MorreyQC F) (A H : Mat) (h : H.det = 0) :
    F A ≤ (F (A + H) + F (A - H)) / 2 := by
  obtain ⟨V, hv, a, he⟩ := rotate_column H h
  have hr (M : Mat) : F (M * V) = F M := by
    simpa using hi 1 V (Submonoid.one_mem _) hv M
  have ht := qc_mid_column hc hq (A * V) a
  rw [← he, ← add_mul, ← sub_mul, hr, hr, hr] at ht
  exact ht

theorem qc_implies_roc {F : Mat → ℝ} (hc : Continuous F) (hi : Isotropic F)
    (hq : MorreyQC F) : RankOneConvex F := by
  intro A H h
  apply line_convex_of_midpoint (hc.comp (continuous_const.add (continuous_id.smul continuous_const)))
  intro x y
  have he : (((x - y)/2) • H).det = 0 := by simp [h]
  have ht := qc_midpoint hc hi hq (A + ((x+y)/2) • H) (((x-y)/2) • H) he
  rw [add_assoc, ← add_smul, show (x+y)/2 + (x-y)/2 = x by ring,
    add_sub_assoc, ← sub_smul, show (x+y)/2 - (x-y)/2 = y by ring] at ht
  exact ht

theorem converse : TargetQCtoROC := by
  intro p F _ hc hi _ hq
  exact qc_implies_roc hc hi hq

end Paper1
