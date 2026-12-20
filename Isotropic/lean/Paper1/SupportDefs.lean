import Paper1.ComparisonSetup

/-! The plane, homogeneous ray, and continued profile of §5. -/

noncomputable section
namespace Paper1

def supportPlane (a b l u v : ℝ) : ℝ := a + b * (u + v) + l * u * v

def liftProfile (p : ℝ) (g : ℝ → ℝ) (u v : ℝ) : ℝ := u ^ p * g (v / u)

def ray (p m u v : ℝ) : ℝ := m * u ^ p * ((p - 2) / p - v / u)

def continued (p m z : ℝ) (g : ℝ → ℝ) (y : ℝ) : ℝ :=
  if y ≤ z then g y else m * ((p - 2) / p - y)

theorem ray_difference {p u : ℝ} (hp : 1 < p) (hu : 0 ≤ u) (a b l m v : ℝ) :
    ray p m u v - supportPlane a b l u v =
      (m * ((p - 2) / p) * u ^ p - a - b * u) - comparisonH p b l m u * v := by
  rcases hu.eq_or_lt with h | h
  · subst u
    simp [ray, supportPlane, comparisonH, Real.zero_rpow (zero_lt_one.trans hp).ne',
      Real.zero_rpow (sub_pos.mpr hp).ne']
    ring
  · rw [ray, supportPlane, comparisonH, Real.rpow_sub_one h.ne']
    have hp0 := zero_lt_one.trans hp
    field_simp
    ring

end Paper1
