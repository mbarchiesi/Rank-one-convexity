import Paper1.Statements
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecificLimits.Basic

/-! A sequence of smooth waves with period one, converging in slope to ±1
on opposite halves of a period. Use arccos (cos (2πz) / (1 + δ)) / (2π)
with δ positive tending to zero. -/

noncomputable section
open Set Filter
open scoped Topology ContDiff
namespace Paper1

open Real

private def wave (a z : ℝ) : ℝ :=
  arccos (cos (2 * π * z) / a) / (2 * π)

private def waveScale (n : ℕ) : ℝ := 1 + 1 / ((n : ℝ) + 1)

private theorem waveScale_gt_one (n : ℕ) : 1 < waveScale n := by
  unfold waveScale
  exact lt_add_of_pos_right _ (one_div_pos.mpr (by positivity))

private theorem cos_div_mem {a : ℝ} (ha : 1 < a) (z : ℝ) :
    cos z / a ∈ Ioo (-1 : ℝ) 1 := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  constructor
  · rw [lt_div_iff₀ ha₀]
    linarith only [Real.neg_one_le_cos z, ha]
  · rw [div_lt_iff₀ ha₀]
    linarith only [Real.cos_le_one z, ha]

private theorem wave_smooth {a : ℝ} (ha : 1 < a) :
    ContDiff ℝ ∞ (wave a) := by
  have hlin : ContDiff ℝ ∞ (fun z : ℝ ↦ 2 * π * z) :=
    contDiff_const.mul contDiff_id
  have hcos : ContDiff ℝ ∞ (fun z : ℝ ↦ cos (2 * π * z) / a) :=
    (Real.contDiff_cos.comp hlin).div_const a
  rw [contDiff_iff_contDiffAt]
  intro z
  have hmem := cos_div_mem ha (2 * π * z)
  have harccos : ContDiffAt ℝ ∞ arccos (cos (2 * π * z) / a) :=
    Real.contDiffAt_arccos (ne_of_gt hmem.1) (ne_of_lt hmem.2)
  exact (harccos.comp z hcos.contDiffAt).div_const (2 * π)

private theorem wave_periodic (a : ℝ) : Function.Periodic (wave a) 1 := by
  intro z
  simp [wave, mul_add, Real.cos_add_two_pi]

private theorem wave_radicand_pos {a : ℝ} (ha : 1 < a) (z : ℝ) :
    0 < a ^ 2 - cos z ^ 2 := by
  nlinarith only [sq_nonneg (a - 1), Real.sin_sq_add_cos_sq z, sq_nonneg (sin z), ha]

private theorem wave_deriv {a : ℝ} (ha : 1 < a) (z : ℝ) :
    deriv (wave a) z = sin (2 * π * z) / √(a ^ 2 - cos (2 * π * z) ^ 2) := by
  have ha₀ : 0 < a := zero_lt_one.trans ha
  have hπ : 2 * π ≠ 0 := (mul_pos two_pos Real.pi_pos).ne'
  let θ := 2 * π * z
  have hlin : HasDerivAt (fun z : ℝ ↦ 2 * π * z) (2 * π) z := by
    simpa only [mul_one] using (hasDerivAt_id' z).const_mul (2 * π)
  have hcos : HasDerivAt (fun z : ℝ ↦ cos (2 * π * z) / a)
      (-sin θ * (2 * π) / a) z := by
    simpa only [Function.comp_apply] using
      ((Real.hasDerivAt_cos θ).comp z hlin).div_const a
  have hmem := cos_div_mem ha θ
  have hderiv := ((Real.hasDerivAt_arccos (ne_of_gt hmem.1) (ne_of_lt hmem.2)).comp z
    hcos).div_const (2 * π)
  have hrad := wave_radicand_pos ha θ
  have hsqrt : √(1 - (cos θ / a) ^ 2) = √(a ^ 2 - cos θ ^ 2) / a := by
    rw [show 1 - (cos θ / a) ^ 2 = (a ^ 2 - cos θ ^ 2) / a ^ 2 by
      field_simp]
    rw [Real.sqrt_div hrad.le, Real.sqrt_sq ha₀.le]
  change deriv (wave a) z = sin θ / √(a ^ 2 - cos θ ^ 2)
  unfold wave
  simp only [Function.comp_apply] at hderiv
  rw [hderiv.deriv]
  change -(1 / √(1 - (cos θ / a) ^ 2)) * (-sin θ * (2 * π) / a) / (2 * π) =
    sin θ / √(a ^ 2 - cos θ ^ 2)
  rw [hsqrt]
  field_simp [ha₀.ne', hπ, (Real.sqrt_pos.2 hrad).ne']

private theorem wave_deriv_bound {a : ℝ} (ha : 1 < a) (z : ℝ) :
    |deriv (wave a) z| ≤ 1 := by
  rw [wave_deriv ha, abs_div, abs_of_nonneg (Real.sqrt_nonneg _),
    div_le_iff₀ (Real.sqrt_pos.2 (wave_radicand_pos ha _)), one_mul, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  nlinarith only [Real.sin_sq_add_cos_sq (2 * π * z), sq_nonneg (a - 1), ha]

private theorem wave_deriv_tendsto (z : ℝ) (hz : sin (2 * π * z) ≠ 0) :
    Tendsto (fun n ↦ deriv (wave (waveScale n)) z) atTop
      (𝓝 (sin (2 * π * z) / |sin (2 * π * z)|)) := by
  let θ := 2 * π * z
  have hsqrt : √((1 : ℝ) ^ 2 - cos θ ^ 2) = |sin θ| := by
    rw [one_pow, ← Real.sin_sq, Real.sqrt_sq_eq_abs]
  have hscale : Tendsto waveScale atTop (𝓝 1) := by
    unfold waveScale
    simpa only [add_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
  have hden : ContinuousAt (fun a : ℝ ↦ √(a ^ 2 - cos θ ^ 2)) 1 :=
    ((continuousAt_id.pow 2).sub continuousAt_const).sqrt
  have hden₀ : √((1 : ℝ) ^ 2 - cos θ ^ 2) ≠ 0 := by
    rw [hsqrt]
    exact abs_ne_zero.mpr hz
  have hquot : ContinuousAt (fun a : ℝ ↦ sin θ / √(a ^ 2 - cos θ ^ 2)) 1 :=
    continuousAt_const.div hden hden₀
  have hlim := hquot.tendsto.comp hscale
  change Tendsto (fun n ↦ sin θ / √(waveScale n ^ 2 - cos θ ^ 2)) atTop
    (𝓝 (sin θ / √((1 : ℝ) ^ 2 - cos θ ^ 2))) at hlim
  rw [hsqrt] at hlim
  exact hlim.congr (fun n ↦ (wave_deriv (waveScale_gt_one n) z).symm)

theorem smooth_wave :
    ∃ ψ : ℕ → ℝ → ℝ, (∀ n, ContDiff ℝ ∞ (ψ n)) ∧
      (∀ n, Function.Periodic (ψ n) 1) ∧ (∀ n t, |deriv (ψ n) t| ≤ 1) ∧
      (∀ t ∈ Ioo (0 : ℝ) (1/2), Tendsto (fun n ↦ deriv (ψ n) t) atTop (𝓝 1)) ∧
      (∀ t ∈ Ioo (1/2 : ℝ) 1, Tendsto (fun n ↦ deriv (ψ n) t) atTop (𝓝 (-1))) := by
  have hπ : 0 < 2 * π := mul_pos two_pos Real.pi_pos
  refine ⟨fun n ↦ wave (waveScale n), fun n ↦ wave_smooth (waveScale_gt_one n),
    fun n ↦ wave_periodic (waveScale n), fun n ↦ wave_deriv_bound (waveScale_gt_one n),
    ?_, ?_⟩
  · intro z hz
    have hu := mul_lt_mul_of_pos_left hz.2 hπ
    have hs := Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ hz.1)
      (show 2 * π * z < π by linarith only [hu])
    simpa [abs_of_pos hs, hs.ne'] using wave_deriv_tendsto z hs.ne'
  · intro z hz
    have hl := mul_lt_mul_of_pos_left hz.1 hπ
    have hu := mul_lt_mul_of_pos_left hz.2 hπ
    have hs : sin (2 * π * z) < 0 := by
      rw [← Real.sin_sub_two_pi]
      exact Real.sin_neg_of_neg_of_neg_pi_lt (by linarith only [hu]) (by linarith only [hl])
    simpa [abs_of_neg hs, div_neg_self hs.ne] using wave_deriv_tendsto z hs.ne

end Paper1
