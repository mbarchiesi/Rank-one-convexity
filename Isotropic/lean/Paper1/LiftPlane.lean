import Paper1.ContactDefs
import Paper1.Moduli
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! Lift the signed plane to a finite convex function of (A,d). Express the
linear part by (h+k)*s+(h-k)*t, compose with the first projection and add
a linear function of the last coordinate. Use det_moduli on the graph. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem lift_plane_contact {p a h k l z : ℝ} {F : Mat → ℝ} (hp : 0 < p)
    (hi : Isotropic F) (hh : Homogeneous p F) (hk : |k| ≤ h)
    (hl : ∀ u v : ℝ, |v| ≤ u → a + h * u + k * v + l * u * v ≤ liftProfile p (profile F) u v)
    (he : a + h + k * z + l * z = profile F z) :
    PcContact F z := by
  let G : Mat × ℝ → ℝ := fun x ↦ (h + k) * s x.1 + (h - k) * t x.1 + l * x.2 + a
  have hplus : 0 ≤ h + k := by linarith only [(abs_le.mp hk).1]
  have hminus : 0 ≤ h - k := by linarith only [(abs_le.mp hk).2]
  have hs : ConvexOn ℝ univ (fun x : Mat × ℝ ↦ s x.1) := by
    simpa only [preimage_univ, Function.comp_apply, LinearMap.fst_apply] using!
      s_convex.comp_linearMap (LinearMap.fst ℝ Mat ℝ)
  have ht : ConvexOn ℝ univ (fun x : Mat × ℝ ↦ t x.1) := by
    simpa only [preimage_univ, Function.comp_apply, LinearMap.fst_apply] using!
      t_convex.comp_linearMap (LinearMap.fst ℝ Mat ℝ)
  have hd : ConvexOn ℝ univ (fun x : Mat × ℝ ↦ l * x.2) :=
    (l • LinearMap.snd ℝ Mat ℝ).convexOn convex_univ
  have hG : ConvexOn ℝ univ G := (((hs.smul hplus).add (ht.smul hminus)).add hd).add_const a
  have hgraph (A : Mat) : G (A, A.det) =
      a + h * (s A + t A) + k * (s A - t A) + l * ((s A + t A) * (s A - t A)) := by
    rw [det_moduli A]
    dsimp [G]
    ring
  refine ⟨G, hG, ?_, ?_⟩
  · intro A
    rw [hgraph, profile_rep hp hi hh A]
    simpa only [mul_assoc, liftProfile] using hl _ _ (moduli_bound A)
  · intro A hu hv
    rw [hgraph, profile_rep hp hi hh A, hu, hv]
    simpa only [mul_one, one_mul, Real.one_rpow, div_one] using he

end Paper1
