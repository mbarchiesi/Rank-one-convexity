import Paper1.Tilt
import Paper1.DualSlope
import Paper1.Radial

/-! Contact with a linear tilt and the radial first-order conditions in §5. -/

noncomputable section
open Set
namespace Paper1

structure Tilted (g w γ : ℝ → ℝ) : Prop where
  continuous : Continuous w
  monotone : Monotone w
  mem (q : ℝ) : w q ∈ Icc (-1 : ℝ) 1
  value (q : ℝ) : γ q = g (w q) - q * w q
  strict (q z : ℝ) : z ∈ Icc (-1 : ℝ) 1 → z ≠ w q → γ q < g z - q * z

theorem exists_tilted {g : ℝ → ℝ} (hc : ContinuousOn g (Icc (-1) 1))
    (hs : StrictConvexOn ℝ (Icc (-1) 1) g) : ∃ w γ, Tilted g w γ := by
  obtain ⟨w, hw, hm, he⟩ := tilt_selection hc hs
  exact ⟨w, fun q ↦ g (w q) - q * w q, hw, hm, fun q ↦ (he q).1, fun _ ↦ rfl,
    fun q ↦ (he q).2⟩

namespace Tilted
variable {g w γ : ℝ → ℝ} (h : Tilted g w γ)
include h

theorem lower (q z : ℝ) (hz : z ∈ Icc (-1 : ℝ) 1) : γ q ≤ g z - q * z := by
  by_cases he : z = w q
  · rw [he, h.value]
  · exact (h.strict q z hz he).le

theorem of_support {z q : ℝ} (hz : z ∈ Icc (-1 : ℝ) 1)
    (hs : ∀ y ∈ Icc (-1 : ℝ) 1, g z + (y - z) * q ≤ g y) : w q = z := by
  by_contra hn
  have ht := h.strict q z hz (Ne.symm hn)
  rw [h.value] at ht
  linarith only [ht, hs (w q) (h.mem q)]

theorem upper (q r : ℝ) : γ r ≤ γ q - (r - q) * w q := by
  rw [h.value q]
  linarith only [h.lower r (w q) (h.mem q)]

theorem derivative (q : ℝ) : HasDerivAt γ (-w q) q :=
  tilt_derivative h.continuous h.upper q

theorem gap_le {p a b l u z : ℝ} (hu : 0 < u) (hz : z ∈ Icc (-1 : ℝ) 1) :
    radialGap p a b l γ u ≤
      u ^ p * g z - (a + b * (u + u * z) + l * u * (u * z)) := by
  rw [← radial_identity hu]
  exact sub_le_sub_right (sub_le_sub_right
    (mul_le_mul_of_nonneg_left (h.lower _ z hz) (Real.rpow_nonneg hu.le p)) _) _

theorem gap_eq {p a b l u : ℝ} (hu : 0 < u) :
    let z := w (radialTilt p b l u)
    radialGap p a b l γ u = u ^ p * g z - (a + b * (u + u * z) + l * u * (u * z)) := by
  unfold radialGap
  rw [h.value]
  exact radial_identity hu g

theorem gap_derivative {p a b l u : ℝ} (hu : 0 < u) :
    let z := w (radialTilt p b l u)
    HasDerivAt (radialGap p a b l γ)
      (p * u ^ (p - 1) * g z - b * (1 + z) - 2 * l * u * z) u := by
  have hd := radial_derivative (a := a) hu (h.derivative (radialTilt p b l u))
  rw [h.value, sub_add_cancel] at hd
  exact hd

end Tilted
end Paper1
