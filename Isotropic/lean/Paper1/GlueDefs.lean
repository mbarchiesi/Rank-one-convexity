import Paper1.ContactDefs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! The two pieces of the supporting integrand, in the coordinates
u = s + t, v = s - t. The inner plane includes the interface. -/

noncomputable section
namespace Paper1

def glue (p a b l m R c u v : ℝ) : ℝ :=
  if u ≤ R then supportPlane a b l u v else ray p m u v - c

def onCone (f : ℝ → ℝ → ℝ) (A : Mat) : ℝ := f (s A + t A) (s A - t A)

end Paper1
