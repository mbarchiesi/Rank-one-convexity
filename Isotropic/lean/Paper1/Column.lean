import Paper1.Statements
import Paper1.Core
import Paper1.Rotation
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.MeasureTheory.Integral.Prod

/-! Right rotation of a singular matrix into a single column. A smooth scalar test
with period one gives a one-dimensional inequality by the product measure on the cell. -/

noncomputable section
open Set MeasureTheory
open scoped ContDiff Matrix
namespace Paper1

def column (a : Plane) : Mat := Matrix.of fun i j ↦ if j = 0 then a i else 0

theorem rotate_column (H : Mat) (h : H.det = 0) :
    ∃ V : Mat, V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ ∧
      ∃ a : Plane, H * V = column a := by
  obtain ⟨U, V, hU, hV, hUV⟩ := signed_rotation H
  have hst : s H - t H = 0 := by
    rcases mul_eq_zero.mp ((det_moduli H).trans h) with hsum | hdiff
    · have hs : 0 ≤ s H := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
      have ht : 0 ≤ t H := div_nonneg (Real.sqrt_nonneg _) (by norm_num)
      linarith only [hs, ht, hsum]
    · exact hdiff
  rw [hst] at hUV
  have hUinv : Uᵀ * U = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 2) ℝ).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hU).1
  have hmul : H * V = Uᵀ * (!![s H + t H, 0; 0, 0] : Mat) := by
    rw [← hUV, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hUinv, Matrix.one_mul]
  refine ⟨V, hV, fun i ↦ (H * V) i 0, Matrix.ext fun i ↦ Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
  · simp [column]
  · rw [hmul]
    simp [column, Matrix.mul_apply, Fin.sum_univ_two]

private lemma jac_scalar_test (a : Plane) (ψ : ℝ → ℝ) (hd : Differentiable ℝ ψ)
    (x : Plane) : jac (fun y : Plane ↦ ψ (y 0) • a) x = deriv ψ (x 0) • column a := by
  let e : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have he : ∀ y : Plane, e y = y 0 := fun _ ↦ rfl
  let D := ContinuousLinearMap.toSpanSingleton ℝ (deriv ψ (x 0))
  have hψ : HasFDerivAt ψ D (e x) := (hd (x 0)).hasDerivAt.hasFDerivAt
  have hφ : HasFDerivAt (fun y : Plane ↦ ψ (y 0) • a) ((D.comp e).smulRight a) x :=
    HasFDerivAt.smul_const (hψ.comp x e.hasFDerivAt) a
  refine Matrix.ext fun i j ↦ ?_
  simp only [jac, Matrix.of_apply, hφ.fderiv, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, D, ContinuousLinearMap.toSpanSingleton_apply, he,
    column, Matrix.smul_apply]
  by_cases hj : j = 0
  · subst j
    simp
  · simp [hj]

private lemma integral_first_coordinate (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ x in Icc (0 : Plane) 1, g (x 0)) = ∫ y in Icc (0 : ℝ) 1, g y := by
  let I := Icc (0 : ℝ) 1
  let e : Plane ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  have he : e ⁻¹' (I ×ˢ I) = Icc (0 : Plane) 1 := by
    ext x
    change (x 0 ∈ I ∧ x 1 ∈ I) ↔ x ∈ Icc (0 : Plane) 1
    constructor
    · intro h
      have hx : ∀ i : Fin 2, x i ∈ I := Fin.forall_fin_two.2 h
      exact ⟨fun i ↦ (hx i).1, fun i ↦ (hx i).2⟩
    · intro h
      exact ⟨⟨h.1 0, h.2 0⟩, ⟨h.1 1, h.2 1⟩⟩
  have hp : MeasurePreserving e volume volume := volume_preserving_finTwoArrow ℝ
  have htrans := hp.setIntegral_preimage_emb e.measurableEmbedding (fun z ↦ g z.1) (I ×ˢ I)
  rw [he] at htrans
  change (∫ x in Icc (0 : Plane) 1, g (x 0)) =
    ∫ z in I ×ˢ I, g z.1 ∂(volume : Measure ℝ).prod volume at htrans
  rw [htrans]
  have hgi : IntegrableOn (fun z : ℝ × ℝ ↦ g z.1) (I ×ˢ I) volume :=
    (hg.comp continuous_fst).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  change Integrable (fun z : ℝ × ℝ ↦ g z.1) (((volume : Measure ℝ).prod volume).restrict
    (I ×ˢ I)) at hgi
  rw [← Measure.prod_restrict] at hgi ⊢
  rw [integral_prod _ hgi]
  simp [I, Measure.real, Real.volume_Icc]

theorem qc_column {F : Mat → ℝ} (hc : Continuous F) (hq : MorreyQC F)
    (A : Mat) (a : Plane) (ψ : ℝ → ℝ) (hs : ContDiff ℝ ∞ ψ) (hp : Function.Periodic ψ 1) :
    F A ≤ ∫ t in Icc (0 : ℝ) 1, F (A + deriv ψ t • column a) := by
  let φ : Plane → Plane := fun x ↦ ψ (x 0) • a
  let e : Plane →L[ℝ] ℝ := ContinuousLinearMap.proj (0 : Fin 2)
  have hφ : ContDiff ℝ ∞ φ := ContDiff.smul_const (hs.comp e.contDiff) a
  have hper (i : Fin 2) : Function.Periodic φ (Pi.single i (1 : ℝ)) := by
    intro x
    change ψ (x 0 + (Pi.single i (1 : ℝ) : Plane) 0) • a = ψ (x 0) • a
    by_cases hi : i = 0
    · subst i
      rw [Pi.single_eq_same, hp]
    · rw [Pi.single_eq_of_ne (Ne.symm hi), add_zero]
  obtain ⟨hd, hd'⟩ := contDiff_infty_iff_deriv.mp hs
  have hMorrey := hq A φ hφ hper
  simp_rw [show ∀ x, jac φ x = deriv ψ (x 0) • column a from jac_scalar_test a ψ hd] at hMorrey
  let g : ℝ → ℝ := fun y ↦ F (A + deriv ψ y • column a)
  have hg : Continuous g := hc.comp (continuous_const.add (hd'.continuous.smul continuous_const))
  exact (integral_first_coordinate g hg) ▸ hMorrey

end Paper1
