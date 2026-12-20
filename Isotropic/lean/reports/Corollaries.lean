import Paper1

/-! Audit appendix. Repackage the seven verified conclusions in the order
of the paper and compare the two integral formulations of the disk input. -/

open Set MeasureTheory
open scoped Matrix.Norms.Frobenius ContDiff
namespace Paper1.Audit

theorem theorem11 (ha : DiskQC) {p : ℝ} {F : Mat → ℝ} (hp : 1 < p)
    (hc : Continuous F) (hi : Isotropic F) (hh : Homogeneous p F) :
    MorreyQC F ↔ RankOneConvex F :=
  ⟨converse p F hp hc hi hh, forward ha p F hp hc hi hh⟩

theorem theorem12 {p : ℝ} {F : Mat → ℝ} (hp : 1 < p) (hc : Continuous F)
    (hi : Isotropic F) (hh : Homogeneous p F) (hr : RankOneConvex F) :
    (2 < p → (Polyconvex F ↔ ∀ A, 0 ≤ F A)) ∧
    (p = 2 → Polyconvex F) ∧
    (p < 2 → (Polyconvex F ↔ ConvexOn ℝ univ F)) :=
  ⟨fun h ↦ ⟨super_nec p F hp hc hi hh hr h, super_suff p F hp hc hi hh hr h⟩,
    quadratic p F hp hc hi hh hr,
    fun h ↦ ⟨sub_nec p F hp hc hi hh hr h, sub_suff p F hp hc hi hh hr h⟩⟩

theorem disk_difference_iff : DiskQC ↔
    ∀ (A : Mat) (φ : Plane → Plane), ContDiff ℝ ∞ φ →
      (∀ j : Fin 2, Function.Periodic φ (Pi.single j (1 : ℝ))) →
      0 ≤ ∫ x in Icc (0 : Plane) 1, (disk (A + jac φ x) - disk A) := by
  unfold DiskQC MorreyQC
  refine forall_congr' fun A ↦ forall_congr' fun φ ↦ ?_
  refine forall_congr' fun hs ↦ forall_congr' fun _ ↦ ?_
  rw [integral_sub (cell_integrable disk_continuous A hs)
    (cell_integrable (show Continuous (fun _ : Mat ↦ disk A) from continuous_const) A hs)]
  simp [Measure.real, volume_cell]

/-- Consequence following Theorem 1.2 in the introduction. -/
theorem positive_part {p : ℝ} {F : Mat → ℝ} (hp : 2 ≤ p) (hc : Continuous F)
    (hi : Isotropic F) (hh : Homogeneous p F) (hr : RankOneConvex F) :
    Polyconvex (fun A ↦ max (F A) 0) := by
  let G (A : Mat) := max (F A) 0
  have hp₁ : 1 < p := lt_of_lt_of_le (by norm_num) hp
  have hc' : Continuous G := hc.max continuous_const
  have hi' : Isotropic G := by
    intro U V hu hv A
    simp only [G, hi U V hu hv A]
  have hh' : Homogeneous p G := by
    intro r h A
    simp only [G, hh r h A, mul_max_of_nonneg _ _ (Real.rpow_nonneg h.le p), mul_zero]
  have hr' : RankOneConvex G := fun A H h ↦
    (hr A H h).sup (convexOn_const 0 convex_univ)
  rcases hp.eq_or_lt with he | ht
  · exact quadratic p G hp₁ hc' hi' hh' hr' he.symm
  · exact super_suff p G hp₁ hc' hi' hh' hr' ht (fun A ↦ le_max_right (F A) 0)

#print axioms positive_part
#print axioms theorem11
#print axioms theorem12
#print axioms disk_difference_iff
end Paper1.Audit
