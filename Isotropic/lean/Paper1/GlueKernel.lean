import Paper1.QCOperations
import Paper1.TruncateKernel

/-! Regularize the power to the left of R to get a jointly continuous
function. Only the values on the compact interval [R,M] are integrated. -/

noncomputable section
open Set MeasureTheory
open scoped Matrix.Norms.Frobenius
namespace Paper1

def kernel (p R r : ℝ) (A : Mat) : ℝ :=
  max (s A + t A - r) 0 * (r - (s A - t A)) * (max R r) ^ (p - 3)

theorem kernel_cqc (ha : DiskQC) (p : ℝ) {R M : ℝ} (hR : 0 < R) (hM : R ≤ M) :
    CQC (fun A ↦ ∫ r in R..M, kernel p R r A) := by
  apply integral_cqc hM (f := kernel p R)
  · have hs : Continuous (fun z : ℝ × Mat ↦ s z.2) := s_continuous.comp continuous_snd
    have ht : Continuous (fun z : ℝ × Mat ↦ t z.2) := t_continuous.comp continuous_snd
    have hw : Continuous (fun z : ℝ × Mat ↦ (max R z.1) ^ (p - 3)) :=
      (continuous_const.max continuous_fst).rpow_const fun z ↦
        Or.inl (hR.trans_le (le_max_left R z.1)).ne'
    exact ((((hs.add ht).sub continuous_fst).max continuous_const).mul
      (continuous_fst.sub (hs.sub ht))).mul hw
  · intro r hr
    have he : kernel p R r = fun A ↦ (max R r) ^ (p - 3) * diskExcess r A := by
      funext A
      rw [kernel, disk_excess_formula (hR.trans_le hr.1), mul_comm]
    rw [he]
    exact ((excess_cqc ha r).mul
      (Real.rpow_nonneg (hR.le.trans (le_max_left R r)) (p - 3))).2

theorem comparison_slope {p b l m R : ℝ} (hR : 0 < R) :
    deriv (comparisonH p b l m) R = l + m * (p - 1) * R ^ (p - 2) := by
  have hid := hasDerivAt_id' R
  have hd := ((hid.const_mul l).const_add b).add
    ((hid.rpow_const (p := p - 1) (Or.inl hR.ne')).const_mul m)
  rw [show p - 1 - 1 = p - 2 by ring] at hd
  convert hd.deriv using 1 <;> try rfl
  ring

end Paper1
