import Paper1.Contact
import Paper1.PowerShape
import Paper1.Roots

/-! The two comparison radii and the sign at a stationary radius.
The contact slope at radius u is (b + l u) u^(1-p). -/

noncomputable section
open Set
namespace Paper1

def comparisonH (p b l m u : ℝ) : ℝ := b + l * u + m * u ^ (p - 1)

theorem comparison_roots {p b l m : ℝ} (hp : 1 < p) (hb : 0 < b)
    (hm : 0 < m * (p - 2)) (hj : b + (p - 2) * (b + l) < 0)
    (h1 : b + l < -m) :
    let H := comparisonH p b l m
    ∃ r R : ℝ, 0 < r ∧ r < 1 ∧ 1 < R ∧ H r = 0 ∧ H R = 0 ∧
      (∀ u ∈ Ioo r R, H u < 0) ∧ (∀ u ∈ Ico 0 r, 0 < H u) ∧
      (∀ u > R, 0 < H u) ∧ 0 < deriv H R := by
  have hl (ht : p < 2) : 0 < l := by
    by_contra! h
    nlinarith only [hj, mul_pos (sub_pos.mpr hp) hb,
      mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ht.le) h]
  obtain ⟨hc, hs, hzero, ht⟩ := comparison_shape hp hb hm hl
  have hle : comparisonH p b l m 1 < 0 := by
    simp only [comparisonH, mul_one, Real.one_rpow]
    linarith
  obtain ⟨r, R, hr, hr1, hR, h0, h0', hn, hL, hR', hd⟩ :=
    two_roots hc hs (hb.trans_eq hzero.symm) hle ht
  refine ⟨r, R, hr, hr1, hR, h0, h0', hn, hL, hR', hd ?_⟩
  have hR0 := zero_lt_one.trans hR
  have hid := hasDerivAt_id' R
  exact (((hid.const_mul l).const_add b).add ((hid.rpow_const (p := p - 1)
    (Or.inl hR0.ne')).const_mul m)).differentiableAt

theorem radialTilt_mul {p b l u : ℝ} (hu : 0 < u) :
    radialTilt p b l u * u ^ (p - 1) = b + l * u := by
  have hu' := Real.rpow_pos_of_pos hu p
  rw [radialTilt, Real.rpow_sub_one hu.ne']
  field_simp

theorem radialTilt_lt {p b l m u : ℝ} (hu : 0 < u) :
    radialTilt p b l u < -m ↔ comparisonH p b l m u < 0 := by
  rw [← mul_lt_mul_iff_left₀ (Real.rpow_pos_of_pos hu (p - 1)), radialTilt_mul hu, comparisonH]
  constructor <;> intro h <;> linarith

theorem Tilted.stationary_sign {g w γ : ℝ → ℝ} (h : Tilted g w γ)
    {p a b l u : ℝ} (hp : 1 < p) (hu : 0 < u)
    (hs : deriv (radialGap p a b l γ) u = 0)
    (hneg : γ (radialTilt p b l u) + (p - 2) / p * radialTilt p b l u < 0) :
    b + (p - 2) * (b + l * u) < 0 := by
  let q := radialTilt p b l u
  let z := w q
  have hp0 := zero_lt_one.trans hp
  have hd := (h.gap_derivative (p := p) (a := a) (b := b) (l := l) hu).deriv
  rw [hs] at hd
  change 0 = p * u ^ (p - 1) * g z - b * (1 + z) - 2 * l * u * z at hd
  have hq : q * u ^ (p - 1) = b + l * u := radialTilt_mul hu
  rw [h.value] at hneg
  change g z - q * z + (p - 2) / p * q < 0 at hneg
  field_simp at hneg
  rw [mul_zero] at hneg
  have hprod : (1 - z) * (b + (p - 2) * (b + l * u)) < 0 := by
    linarith only [mul_neg_of_neg_of_pos hneg (Real.rpow_pos_of_pos hu (p - 1)), hd,
      congrArg (fun x ↦ (p - 2 - p * z) * x) hq]
  exact neg_of_mul_neg_right hprod (sub_nonneg.mpr (h.mem q).2)

end Paper1
