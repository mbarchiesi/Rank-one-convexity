import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Difference between the homogeneous tangent minorant and a plane in
the trace and determinant coordinates. The additive constant cancels. -/

noncomputable section
namespace Paper1

def tangentGap (p b l w g q x y : ℝ) : ℝ :=
  x ^ p * (g - w * q) + q * y * x ^ (p - 1) - b * (x + y) - l * x * y

end Paper1
