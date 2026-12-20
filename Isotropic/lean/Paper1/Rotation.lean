import Paper1.Statements
import Mathlib.Analysis.Complex.Norm

/-! Rotational reduction of planar matrices using the two complex moduli in §2.1.
Rotate on the left to get equal phases up to sign, then diagonalize. Another
route is to diagonalize the symmetric matrix Aᵀ A using one real rotation.
The signed order is essential. -/

noncomputable section
namespace Paper1

open scoped ComplexConjugate

private def rotation (z : ℂ) : Mat := !![z.re, -z.im; z.im, z.re]

private def conformalPart (A : Mat) : ℂ := ⟨A 0 0 + A 1 1, A 1 0 - A 0 1⟩

private def anticonformalPart (A : Mat) : ℂ := ⟨A 0 0 - A 1 1, A 1 0 + A 0 1⟩

private lemma rotation_mem {z : ℂ} (hz : ‖z‖ = 1) :
    rotation z ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [rotation, Matrix.of_mem_specialOrthogonalGroup_fin_two_iff]
  have h := Complex.sq_norm z
  rw [hz, one_pow, Complex.normSq_apply] at h
  refine ⟨rfl, rfl, ?_⟩
  nlinarith only [h]

private lemma conformalPart_rotate (A : Mat) (L R : ℂ) :
    conformalPart (rotation L * A * rotation R) = (L * R) * conformalPart A := by
  apply Complex.ext <;>
    simp [conformalPart, rotation, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_two] <;> ring

private lemma anticonformalPart_rotate (A : Mat) (L R : ℂ) :
    anticonformalPart (rotation L * A * rotation R) = (L * conj R) * anticonformalPart A := by
  apply Complex.ext <;>
    simp [anticonformalPart, rotation, Matrix.mul_apply, Matrix.vecMul_apply_eq_sum,
      Fin.sum_univ_two] <;> ring

private lemma diagonal_of_parts (A : Mat) (u v : ℝ)
    (hu : conformalPart A = ((2 * u : ℝ) : ℂ))
    (hv : anticonformalPart A = ((2 * v : ℝ) : ℂ)) :
    A = !![u + v, 0; 0, u - v] := by
  have hur : A 0 0 + A 1 1 = 2 * u := congrArg Complex.re hu
  have hui : A 1 0 - A 0 1 = 0 := congrArg Complex.im hu
  have hvr : A 0 0 - A 1 1 = 2 * v := congrArg Complex.re hv
  have hvi : A 1 0 + A 0 1 = 0 := congrArg Complex.im hv
  rw [← A.etaExpand_eq]
  have h00 : A 0 0 = u + v := by linarith only [hur, hvr]
  have h01 : A 0 1 = 0 := by linarith only [hui, hvi]
  have h10 : A 1 0 = 0 := by linarith only [hui, hvi]
  have h11 : A 1 1 = u - v := by linarith only [hur, hvr]
  change !![A 0 0, A 0 1; A 1 0, A 1 1] = !![u + v, 0; 0, u - v]
  rw [h00, h01, h10, h11]

private lemma align_phase (z : ℂ) : ∃ p : ℂ, ‖p‖ = 1 ∧ p * z = (‖z‖ : ℂ) := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  have hnorm : ‖z‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hcast : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hnorm
  refine ⟨conj z / (‖z‖ : ℂ), ?_, ?_⟩
  · rw [norm_div, Complex.norm_conj, Complex.norm_of_nonneg (norm_nonneg z), div_self hnorm]
  · rw [div_mul_eq_mul_div, mul_comm (conj z) z, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow, pow_two, mul_div_cancel_right₀ _ hcast]

private lemma unit_square_root {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ L : ℂ, ‖L‖ = 1 ∧ L ^ 2 = z := by
  have hnorm : z.re ^ 2 + z.im ^ 2 = 1 := by
    have h := Complex.sq_norm z
    rw [hz, one_pow, Complex.normSq_apply] at h
    nlinarith only [h]
  by_cases hre : z.re = -1
  · have him : z.im = 0 := by
      rw [hre] at hnorm
      nlinarith only [hnorm]
    refine ⟨Complex.I, by simp, ?_⟩
    rw [Complex.I_sq]
    exact Complex.ext (by simp [hre]) (by simp [him])
  have hpos : 0 < (1 + z.re) / 2 := by
    have hle : |z.re| ≤ 1 := by simpa [hz] using Complex.abs_re_le_norm z
    have hlt : -1 < z.re := lt_of_le_of_ne (abs_le.mp hle).1 (Ne.symm hre)
    linarith only [hlt]
  let x := Real.sqrt ((1 + z.re) / 2)
  have hx : x ^ 2 = (1 + z.re) / 2 := Real.sq_sqrt hpos.le
  have hxpos : 0 < x := Real.sqrt_pos.mpr hpos
  have hden : 2 * x ≠ 0 := ne_of_gt (mul_pos (by norm_num) hxpos)
  let y := z.im / (2 * x)
  have hxy : 2 * x * y = z.im := mul_div_cancel₀ _ hden
  have hy : y ^ 2 = (1 - z.re) / 2 := by
    change (z.im / (2 * x)) ^ 2 = _
    rw [div_pow, div_eq_iff (pow_ne_zero _ hden)]
    calc
      z.im ^ 2 = 1 - z.re ^ 2 := by linarith only [hnorm]
      _ = (1 - z.re) / 2 * (4 * x ^ 2) := by rw [hx]; ring
      _ = (1 - z.re) / 2 * (2 * x) ^ 2 := by ring
  refine ⟨⟨x, y⟩, ?_, ?_⟩
  · have hsum : (1 + z.re) / 2 + (1 - z.re) / 2 = 1 := by ring
    rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, hx, hy, hsum, Real.sqrt_one]
  · rw [pow_two]
    apply Complex.ext
    · change x * x - y * y = z.re
      nlinarith only [hx, hy]
    · change x * y + y * x = z.im
      nlinarith only [hxy]

private lemma split_phases (p q : ℂ) (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    ∃ L R : ℂ, ‖L‖ = 1 ∧ ‖R‖ = 1 ∧ L * R = p ∧ L * conj R = q := by
  -- Multiplying the two phase equations gives L ^ 2 = p * q because R has norm one.
  obtain ⟨L, hL, hsq⟩ := unit_square_root (z := p * q) (by rw [norm_mul, hp, hq, one_mul])
  have hLconj : L * conj L = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hL]
    simp
  have hpconj : p * conj p = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hp]
    simp
  refine ⟨L, conj L * p, hL, by rw [norm_mul, Complex.norm_conj, hL, hp, one_mul], ?_, ?_⟩
  · rw [← mul_assoc, hLconj, one_mul]
  · calc
      L * conj (conj L * p) = L ^ 2 * conj p := by simp [pow_two, mul_assoc]
      _ = q * (p * conj p) := by rw [hsq, mul_left_comm q p, mul_assoc]
      _ = q := by rw [hpconj, mul_one]

theorem signed_rotation (A : Mat) :
    ∃ U V : Mat, U ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      U * A * V = !![s A + t A, 0; 0, s A - t A] := by
  obtain ⟨p, hp, hpA⟩ := align_phase (conformalPart A)
  obtain ⟨q, hq, hqA⟩ := align_phase (anticonformalPart A)
  obtain ⟨L, R, hL, hR, hLR, hLRconj⟩ := split_phases p q hp hq
  have hs : ‖conformalPart A‖ = 2 * s A := by
    rw [conformalPart, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, s]
    ring
  have ht : ‖anticonformalPart A‖ = 2 * t A := by
    rw [anticonformalPart, Complex.norm_def, Complex.normSq_mk, ← sq, ← sq, t]
    ring
  refine ⟨rotation L, rotation R, rotation_mem hL, rotation_mem hR, ?_⟩
  apply diagonal_of_parts
  · rw [conformalPart_rotate, hLR, hpA, hs]
  · rw [anticonformalPart_rotate, hLRconj, hqA, ht]

end Paper1
