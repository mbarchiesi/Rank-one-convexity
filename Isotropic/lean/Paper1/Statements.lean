import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Convert
import Mathlib.Tactic.FieldSimp

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff Matrix.Norms.Frobenius

namespace Paper1

abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ
abbrev Plane := Fin 2 → ℝ

def Isotropic (F : Mat → ℝ) : Prop :=
  ∀ U V : Mat, U ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ →
    V ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ → ∀ A : Mat, F (U * A * V) = F A

def Homogeneous (p : ℝ) (F : Mat → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∀ A : Mat, F (r • A) = r ^ p * F A

/-- In two dimensions a zero determinant means rank at most one.
The zero direction gives a constant function. -/
def RankOneConvex (F : Mat → ℝ) : Prop :=
  ∀ A H : Mat, H.det = 0 → ConvexOn ℝ univ (fun t : ℝ ↦ F (A + t • H))

def Polyconvex (F : Mat → ℝ) : Prop :=
  ∃ G : Mat × ℝ → ℝ, ConvexOn ℝ univ G ∧ ∀ A : Mat, G (A, A.det) = F A

def jac (φ : Plane → Plane) (x : Plane) : Mat :=
  Matrix.of fun i j ↦ fderiv ℝ φ x (Pi.single j (1 : ℝ)) i

/-- Smooth periodic maps on the plane, integrated over the unit square. -/
def MorreyQC (F : Mat → ℝ) : Prop :=
  ∀ (A : Mat) (φ : Plane → Plane), ContDiff ℝ ∞ φ →
    (∀ i : Fin 2, Function.Periodic φ (Pi.single i (1 : ℝ))) →
    F A ≤ ∫ x in Icc (0 : Plane) 1, F (A + jac φ x)

def s (A : Mat) : ℝ :=
  Real.sqrt ((A 0 0 + A 1 1)^2 + (A 1 0 - A 0 1)^2) / 2

def t (A : Mat) : ℝ :=
  Real.sqrt ((A 0 0 - A 1 1)^2 + (A 1 0 + A 0 1)^2) / 2

def disk (A : Mat) : ℝ :=
  if s A + t A ≤ 1 then A.det else 2 * s A - 1

def DiskQC : Prop := MorreyQC disk

def TargetQCtoROC : Prop :=
  ∀ (p : ℝ) (F : Mat → ℝ), 1 < p → Continuous F → Isotropic F →
    Homogeneous p F → MorreyQC F → RankOneConvex F

def TargetROCtoQC : Prop :=
  ∀ (p : ℝ) (F : Mat → ℝ), 1 < p → Continuous F → Isotropic F →
    Homogeneous p F → RankOneConvex F → MorreyQC F

def TargetSuperNec : Prop :=
  ∀ (p : ℝ) (F : Mat → ℝ), 1 < p → Continuous F → Isotropic F →
    Homogeneous p F → RankOneConvex F → 2 < p →
    Polyconvex F → ∀ A, 0 ≤ F A

def TargetSuperSuff : Prop :=
  ∀ (p : ℝ) (F : Mat → ℝ), 1 < p → Continuous F → Isotropic F →
    Homogeneous p F → RankOneConvex F → 2 < p →
    (∀ A, 0 ≤ F A) → Polyconvex F

def TargetQuadratic : Prop :=
  ∀ (p : ℝ) (F : Mat → ℝ), 1 < p → Continuous F → Isotropic F →
    Homogeneous p F → RankOneConvex F → p = 2 →
    Polyconvex F

def TargetSubNec : Prop :=
  ∀ (p : ℝ) (F : Mat → ℝ), 1 < p → Continuous F → Isotropic F →
    Homogeneous p F → RankOneConvex F → p < 2 →
    Polyconvex F → ConvexOn ℝ univ F

def TargetSubSuff : Prop :=
  ∀ (p : ℝ) (F : Mat → ℝ), 1 < p → Continuous F → Isotropic F →
    Homogeneous p F → RankOneConvex F → p < 2 →
    ConvexOn ℝ univ F → Polyconvex F

def Target12 : Prop :=
  TargetSuperNec ∧ TargetSuperSuff ∧ TargetQuadratic ∧ TargetSubNec ∧ TargetSubSuff

def MainGoal : Prop :=
  Target12 ∧ TargetQCtoROC ∧ (DiskQC → TargetROCtoQC)

end Paper1
