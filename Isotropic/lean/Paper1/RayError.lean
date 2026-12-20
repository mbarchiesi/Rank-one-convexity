import Paper1.GlueDefs

/-! Inside R, bound |u*v| by R² and |v/u| by one, including u=0. Outside R the two rays coincide. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem ray_error {p m R u v : ℝ} (hp : 1 < p) (hR : 0 < R) (hv : |v| ≤ u) :
    |glue p (m * ((p - 2) / p) * R ^ p) 0 (-m * R ^ (p - 2)) m R 0 u v -
      ray p m u v| ≤ (2 * |m| * (|(p - 2) / p| + 1)) * R ^ p := by
  let k := (p - 2) / p
  have hu : 0 ≤ u := (abs_nonneg v).trans hv
  have hRp : 0 ≤ R ^ p := Real.rpow_nonneg hR.le _
  change |glue p (m * k * R ^ p) 0 (-m * R ^ (p - 2)) m R 0 u v - ray p m u v| ≤
    (2 * |m| * (|k| + 1)) * R ^ p
  by_cases h : u ≤ R
  · rw [glue, ite_eq_left h]
    have huv : |u * v| ≤ R ^ 2 := by
      rw [abs_mul, abs_of_nonneg hu, pow_two]
      exact mul_le_mul h (hv.trans h) (abs_nonneg v) hR.le
    have hpower : R ^ (p - 2) * R ^ 2 = R ^ p := by
      rw [← Real.rpow_two, ← Real.rpow_add hR, sub_add_cancel]
    have hlinear : |(-m * R ^ (p - 2)) * (u * v)| ≤ |m| * R ^ p := by
      have hRpow := Real.rpow_nonneg hR.le (p - 2)
      rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hRpow]
      calc
        _ ≤ |m| * R ^ (p - 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_left huv (mul_nonneg (abs_nonneg _) hRpow)
        _ = |m| * R ^ p := by rw [mul_assoc, hpower]
    have hplane : |supportPlane (m * k * R ^ p) 0 (-m * R ^ (p - 2)) u v| ≤
        |m| * (|k| + 1) * R ^ p := by
      rw [supportPlane, zero_mul, add_zero, mul_assoc (-m * R ^ (p - 2))]
      calc
        _ ≤ |m * k * R ^ p| + |(-m * R ^ (p - 2)) * (u * v)| := abs_add_le _ _
        _ ≤ |m| * |k| * R ^ p + |m| * R ^ p :=
          add_le_add (by rw [abs_mul, abs_mul, abs_of_nonneg hRp]) hlinear
        _ = |m| * (|k| + 1) * R ^ p := by ring
    have hratio : |v / u| ≤ 1 := by
      rcases hu.eq_or_lt with he | hu'
      · simp [← he]
      · rwa [abs_div, abs_of_pos hu', div_le_iff₀ hu', one_mul]
    have hdiff : |k - v / u| ≤ |k| + 1 :=
      (abs_sub _ _).trans (add_le_add le_rfl hratio)
    have hray : |ray p m u v| ≤ |m| * (|k| + 1) * R ^ p := by
      have hpow := Real.rpow_le_rpow hu h (zero_lt_one.trans hp).le
      rw [ray, abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu p)]
      calc
        _ ≤ |m| * R ^ p * (|k| + 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) hdiff
            (abs_nonneg _) (mul_nonneg (abs_nonneg _) hRp)
        _ = |m| * (|k| + 1) * R ^ p := by ring
    calc
      _ ≤ |supportPlane (m * k * R ^ p) 0 (-m * R ^ (p - 2)) u v| + |ray p m u v| := abs_sub _ _
      _ ≤ |m| * (|k| + 1) * R ^ p + |m| * (|k| + 1) * R ^ p := add_le_add hplane hray
      _ = (2 * |m| * (|k| + 1)) * R ^ p := by ring
  · rw [glue, ite_eq_right h, sub_zero, sub_self, abs_zero]
    positivity

end Paper1
