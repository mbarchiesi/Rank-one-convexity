import Paper1.WeakBE
import Paper1.LocalComparison
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

/-! Use the Euclidean vector of four real entries or the Frobenius inner product.
For the strict power on a line combine strict convexity of the norm ball
and strict convexity of positive real powers. -/

noncomputable section
open Set Filter
open scoped BigOperators Matrix Matrix.Norms.Frobenius Topology
namespace Paper1

private theorem frob_norm_entries (A : Mat) :
    ‖A‖ = Real.sqrt (∑ i : Fin 2, ∑ j : Fin 2, (A i j)^2) := by
  rw [Matrix.frobenius_norm_def, Real.sqrt_eq_rpow]
  simp only [Real.rpow_two, Real.norm_eq_abs, sq_abs]

private theorem frob_sq_entries (A : Mat) :
    ‖A‖^2 = ∑ i : Fin 2, ∑ j : Fin 2, (A i j)^2 := by
  rw [frob_norm_entries, Real.sq_sqrt (by positivity)]

private theorem frob_norm_trace (A : Mat) : ‖A‖ = Real.sqrt ((Aᵀ * A).trace) := by
  rw [frob_norm_entries]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, ← pow_two]
  congr 1
  exact Finset.sum_comm

private theorem frob_power_combo {p : ℝ} (hp : 1 < p) {A B : Mat} (hAB : A ≠ B)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) :
    ‖a • A + b • B‖ ^ p < a * ‖A‖ ^ p + b * ‖B‖ ^ p := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  by_cases hn : ‖A‖ = ‖B‖
  · have hid : ‖a • A + b • B‖^2 = a * ‖A‖^2 + b * ‖B‖^2 - a * b * ‖A - B‖^2 := by
      simp only [frob_sq_entries, Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply,
        smul_eq_mul, Fin.sum_univ_two]
      rw [show b = 1 - a by linarith only [hab]]
      ring
    have hpos : 0 < ‖A - B‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hAB)
    have hsq : ‖a • A + b • B‖^2 < ‖A‖^2 := by
      rw [hid, ← hn, ← add_mul, hab, one_mul]
      have h : 0 < a * b * ‖A - B‖^2 := by positivity
      linarith only [h]
    rw [← hn, ← add_mul, hab, one_mul]
    exact Real.rpow_lt_rpow (norm_nonneg _)
      (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg A) hsq) hp0
  · have hnorm : ‖a • A + b • B‖ ≤ a * ‖A‖ + b * ‖B‖ := calc
      _ ≤ ‖a • A‖ + ‖b • B‖ := norm_add_le _ _
      _ = _ := by rw [norm_smul, norm_smul, Real.norm_of_nonneg ha.le, Real.norm_of_nonneg hb.le]
    have hpow := (strictConvexOn_rpow hp).2
      (show ‖A‖ ∈ Ici (0 : ℝ) from norm_nonneg A)
      (show ‖B‖ ∈ Ici (0 : ℝ) from norm_nonneg B) hn ha hb hab
    exact (Real.rpow_le_rpow (norm_nonneg _) hnorm hp0.le).trans_lt hpow

theorem frob_strict {p : ℝ} (hp : 1 < p) :
    StrictRankOne (fun A : Mat ↦ ‖A‖ ^ p) := by
  intro A H _ hH
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ hxy a b ha hb hab
  have hne : A + x • H ≠ A + y • H := by
    intro he
    have hz : (x - y) • H = 0 := by
      rw [sub_smul, sub_eq_zero, add_left_cancel he]
    exact hxy (sub_eq_zero.mp ((smul_eq_zero_iff_left hH).mp hz))
  have hcomb : A + (a * x + b * y) • H = a • (A + x • H) + b • (A + y • H) := by
    rw [smul_add, smul_add, add_add_add_comm, smul_smul, smul_smul,
      ← add_smul, ← add_smul, hab, one_smul]
  change ‖A + (a * x + b * y) • H‖ ^ p < a * ‖A + x • H‖ ^ p + b * ‖A + y • H‖ ^ p
  rw [hcomb]
  exact frob_power_combo hp hne ha hb hab

theorem frob_iso (p : ℝ) : Isotropic (fun A : Mat ↦ ‖A‖ ^ p) := by
  intro U V hU hV A
  have hU' : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hU).1
  have hV' : V * Vᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (Fin 2) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hV).1
  have htrace : ((U * A * V)ᵀ * (U * A * V)).trace = (Aᵀ * A).trace := calc
    _ = (Vᵀ * (Aᵀ * (Uᵀ * U) * A) * V).trace := by
      simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hU', mul_one, Matrix.trace_mul_cycle, hV', one_mul]
  change ‖U * A * V‖ ^ p = ‖A‖ ^ p
  rw [frob_norm_trace, frob_norm_trace, htrace]

theorem frob_profile (p w : ℝ) :
    profile (fun A : Mat ↦ ‖A‖ ^ p) w = (1 + w^2) ^ (p / 2) := by
  change ‖(!![1, 0; 0, w] : Mat)‖ ^ p = (1 + w^2) ^ (p / 2)
  rw [frob_norm_entries]
  have h : (∑ i : Fin 2, ∑ j : Fin 2, ((!![1, 0; 0, w] : Mat) i j)^2) = 1 + w^2 := by
    simp [Fin.sum_univ_two]
  rw [h, Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ 1 + w^2)]
  congr 1
  ring

end Paper1
