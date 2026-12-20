import Paper1.GlueDefs

/-! After expanding the compact moment, cancel the interface terms using H(R)=0 and the constant gap. Real.rpow_add_one reduces both positive bases to exponent p-2, and the remaining identity is rational. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem glue_algebra {p a b l m R c u v : ℝ} (hp : 1 < p) (hR : 0 < R)
    (hu : R ≤ u) (hH : comparisonH p b l m R = 0)
    (hg : ray p m R v - supportPlane a b l R v = c) :
    supportPlane a b l u v + (l + m * (p - 1) * R ^ (p - 2)) * ((u - R) * (R - v)) +
      m * (-((p - 1) * (p - 2) / p) * (u ^ p - R ^ p) +
      (p - 2) * (u + v) * (u ^ (p - 1) - R ^ (p - 1)) -
      (p - 1) * u * v * (u ^ (p - 2) - R ^ (p - 2))) =
      ray p m u v - c := by
  have hu₀ := hR.trans_le hu
  have hp₀ := zero_lt_one.trans hp
  have hb : b = -l * R - m * R ^ (p - 1) := by
    unfold comparisonH at hH
    linarith only [hH]
  rw [ray_difference hp hR.le, hH, zero_mul, sub_zero] at hg
  rw [← hg, hb, supportPlane, ray]
  have hprev (x : ℝ) (hx : x ≠ 0) : x ^ (p - 1) = x ^ (p - 2) * x := by
    rw [show p - 1 = p - 2 + 1 by ring, Real.rpow_add_one hx]
  have hnext (x : ℝ) (hx : x ≠ 0) : x ^ p = x ^ (p - 2) * x * x := by
    calc
      x ^ p = x ^ (p - 1 + 1) := by rw [show p - 1 + 1 = p by ring]
      _ = x ^ (p - 2) * x * x := by rw [Real.rpow_add_one hx, hprev x hx]
  rw [hnext u hu₀.ne', hnext R hR.ne', hprev u hu₀.ne', hprev R hR.ne']
  field_simp [hu₀.ne', hp₀.ne']
  ring

end Paper1
