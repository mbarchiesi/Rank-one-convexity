import Paper1.ContactDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-! A compact continuous family of quasiconvex integrands has quasiconvex
integral. Apply integral_mono_on to the pointwise test inequalities and
swap the two set integrals by Fubini, using compactness of the product. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem qc_integral {R M : ℝ} (h : R ≤ M) {f : ℝ → Mat → ℝ}
    (hc : Continuous (Function.uncurry f)) (hq : ∀ r ∈ Icc R M, MorreyQC (f r)) :
    MorreyQC (fun A ↦ ∫ r in R..M, f r A) := by
  intro A φ hs hp
  let J : Set ℝ := Icc R M
  let C : Set Plane := Icc 0 1
  let X (x : Plane) := A + jac φ x
  let g (r : ℝ) (x : Plane) := f r (X x)
  have hX : Continuous X := continuous_const.add (jac_continuous hs)
  have hpair : Continuous (fun z : ℝ × Plane ↦ (z.1, X z.2)) :=
    continuous_fst.prodMk (hX.comp continuous_snd)
  have hg : Continuous (Function.uncurry g) := hc.comp hpair
  have hi : IntegrableOn (Function.uncurry g) (J ×ˢ C)
      ((volume : Measure ℝ).prod (volume : Measure Plane)) :=
    hg.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hi' : Integrable (Function.uncurry g)
      (((volume : Measure ℝ).restrict J).prod ((volume : Measure Plane).restrict C)) := by
    rwa [Measure.prod_restrict]
  have hfixed : Continuous (fun r : ℝ ↦ (r, A)) := continuous_id.prodMk continuous_const
  have hleft : Continuous (fun r ↦ f r A) := hc.comp hfixed
  have hL : IntegrableOn (fun r ↦ f r A) J volume :=
    hleft.continuousOn.integrableOn_compact isCompact_Icc
  have hR : IntegrableOn (fun r ↦ ∫ x in C, g r x) J volume := hi'.integral_prod_left
  have hle : (∫ r in J, f r A) ≤ ∫ r in J, ∫ x in C, g r x :=
    setIntegral_mono_on hL hR measurableSet_Icc fun r hr ↦ hq r hr A φ hs hp
  have hswap : (∫ r in J, ∫ x in C, g r x) = ∫ x in C, ∫ r in J, g r x :=
    integral_integral_swap hi'
  have hinterval (B : Mat) : (∫ r in R..M, f r B) = ∫ r in J, f r B := by
    change (∫ r in R..M, f r B) = ∫ r in Icc R M, f r B
    rw [intervalIntegral.integral_of_le h, integral_Icc_eq_integral_Ioc]
  change (∫ r in R..M, f r A) ≤ ∫ x in C, ∫ r in R..M, f r (X x)
  simp_rw [hinterval]
  exact hle.trans_eq hswap

theorem qc_on_bounded {G : Mat → ℝ}
    (h : ∀ M : ℝ, 0 < M → ∃ H, MorreyQC H ∧ ∀ A, s A + t A ≤ M → H A = G A) :
    MorreyQC G := by
  intro A φ hs hp
  let X (x : Plane) := A + jac φ x
  let U (B : Mat) := s B + t B
  have hX : Continuous X := continuous_const.add (jac_continuous hs)
  have hUX : Continuous (U ∘ X) := (s_continuous.add t_continuous).comp hX
  obtain ⟨x, _, hmax⟩ := isCompact_Icc.exists_isMaxOn
    (show (Icc (0 : Plane) 1).Nonempty from
      ⟨0, left_mem_Icc.mpr (by intro i; exact zero_le_one)⟩) hUX.continuousOn
  let M := max 1 (max (U A) (U (X x)))
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  obtain ⟨H, hq, hH⟩ := h M hM
  have hA : H A = G A := hH A ((le_max_left _ _).trans (le_max_right _ _))
  have htest (y : Plane) (hy : y ∈ Icc (0 : Plane) 1) : H (X y) = G (X y) :=
    hH _ ((isMaxOn_iff.mp hmax y hy).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hi : H A ≤ ∫ y in Icc (0 : Plane) 1, H (X y) := hq A φ hs hp
  rw [hA] at hi
  exact hi.trans_eq (setIntegral_congr_fun measurableSet_Icc htest)

end Paper1
