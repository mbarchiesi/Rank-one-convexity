import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! The radial comparison for a possibly nonsmooth profile. The only derivative
of the dual problem used here is that of its value, with no derivative of
the minimizing argument. We only use the formulas at positive radii. -/

noncomputable section
namespace Paper1

def radialTilt (p b l u : ℝ) : ℝ := ((b + l * u) * u) / u ^ p

def radialGap (p a b l : ℝ) (γ : ℝ → ℝ) (u : ℝ) : ℝ :=
  u ^ p * γ (radialTilt p b l u) - a - b * u

theorem radial_identity {p a b l u z : ℝ} (hu : 0 < u) (g : ℝ → ℝ) :
    u ^ p * (g z - radialTilt p b l u * z) - a - b * u =
      u ^ p * g z - (a + b * (u + u * z) + l * u * (u * z)) := by
  have hp := Real.rpow_pos_of_pos hu p
  unfold radialTilt
  field_simp
  ring

theorem radial_derivative {p a b l u z : ℝ} {γ : ℝ → ℝ} (hu : 0 < u)
    (hd : HasDerivAt γ (-z) (radialTilt p b l u)) :
    HasDerivAt (radialGap p a b l γ)
      (p * u ^ (p - 1) * (γ (radialTilt p b l u) + radialTilt p b l u * z)
        - b * (1 + z) - 2 * l * u * z) u := by
  have hp := Real.rpow_pos_of_pos hu p
  have hid := hasDerivAt_id' u
  have hpow := hid.rpow_const (p := p) (Or.inl hu.ne')
  have hq := ((((hid.const_mul l).const_add b).mul hid).div hpow hp.ne')
  have hγ := hd.comp u hq
  have h := ((hpow.mul hγ).sub_const a).sub (hid.const_mul b)
  convert h using 1 <;> try rfl
  simp only [Function.comp_apply, Pi.mul_apply, radialTilt, one_mul, mul_one]
  rw [Real.rpow_sub_one hu.ne']
  field_simp
  ring

end Paper1
