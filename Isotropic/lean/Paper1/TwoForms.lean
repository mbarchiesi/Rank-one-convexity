import Paper1.Perturb
import Paper1.ContactTransfer
import Paper1.Comparison

/-! Selection of the two lower supports of §§4–5 for a strict approximation.
Reflection is a transformation of the integrand, not a symmetry assumption. -/

noncomputable section
open Set
open scoped Matrix.Norms.Frobenius
namespace Paper1

theorem SupportsAt.mirror {F : Mat → ℝ} {w q : ℝ} (h : SupportsAt (profile F) w q) :
    SupportsAt (profile (mirror F)) (-w) (-q) := by
  intro z hz
  rw [profile_mirror, profile_mirror, neg_neg]
  have h' := h (-z) (by rw [mem_Icc, ← abs_le, abs_neg]; exact abs_le.mpr hz)
  linarith

theorem Regular.mirror_reg {p : ℝ} {F : Mat → ℝ} (h : Regular p F) :
    Regular p (mirror F) := by
  have hc : Continuous (fun A : Mat ↦ reflection * A) := continuous_const.mul continuous_id
  refine ⟨h.hp, h.continuous.comp hc, ?_, ?_, ?_, ?_⟩
  · intro U V hu hv A
    have hu' : reflection * U * reflection ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
      rw [Matrix.mem_specialOrthogonalGroup_fin_two_iff] at hu ⊢
      simp only [reflection, Matrix.mul_apply, Fin.sum_univ_two]
      simp
      obtain ⟨h₁, h₂, h₃⟩ := hu
      simp [h₁, h₂] at h₃ ⊢
      exact h₃
    have hh := h.iso _ _ hu' hv (reflection * A)
    rw [mul_assoc (reflection * U) reflection, ← mul_assoc reflection reflection,
      reflection_sq, one_mul] at hh
    simpa only [mirror, mul_assoc] using hh
  · intro r hr A
    simp only [mirror, mul_smul_comm, h.hom r hr]
  · intro A H hd hn
    have hh : reflection * H ≠ 0 := by
      intro he
      apply hn
      simpa only [← mul_assoc, reflection_sq, one_mul, mul_zero] using
        congrArg (fun M ↦ reflection * M) he
    simpa only [mirror, mul_add, mul_smul_comm] using
      h.strict (reflection * A) (reflection * H) (by simp [Matrix.det_mul, hd]) hh
  · intro w q hw hq
    have hx := hq.mirror
    rw [mirror_twice] at hx
    simpa only [profile_mirror, mul_neg, neg_mul, neg_neg] using
      h.be (-w) (-q) (by rwa [abs_neg]) hx

structure MovedData (p : ℝ) (F : Mat → ℝ) (z a b l m R c : ℝ) : Prop where
  hb : 0 < b
  hj : b + (p - 2) * (b + l) < 0
  hn : supportPlane a b l 1 ((p - 2) / p) < 0
  hm : 0 < m * (p - 2)
  h₁ : b + l < -m
  hR : 1 < R
  hz : comparisonH p b l m R = 0
  hd : 0 < deriv (comparisonH p b l m) R
  touch : supportPlane a b l 1 z = profile F z
  plane : ∀ u v : ℝ, |v| ≤ u → u ≤ R → supportPlane a b l u v ≤ liftProfile p (profile F) u v
  below : ∀ u v : ℝ, |v| ≤ u → ray p m u v ≤ liftProfile p (profile F) u v
  pos : 0 < c
  gap : ∀ v, ray p m R v - supportPlane a b l R v = c

def TwoForms (p : ℝ) (F : Mat → ℝ) (z : ℝ) : Prop :=
  (∃ C q : ℝ, |(p - 2) * q| ≤ p * C ∧ C + q * z = profile F z ∧
    ∀ y ∈ Icc (-1 : ℝ) 1, C + q * y ≤ profile F y) ∨
    ∃ a b l m R c : ℝ, MovedData p F z a b l m R c

theorem Regular.moved {p z q : ℝ} {F : Mat → ℝ} (h : Regular p F) (hw : |z| < 1)
    (hs : SupportsAt (profile F) z q)
    (hn : profile F z + ((p - 2) / p - z) * q < 0) : TwoForms p F z := by
  let g := profile F
  let b := (p * g z - 2 * z * q) / (1 - z)
  let l := q - b
  let a := g z - b * (1 + z) - l * z
  have h1 := sub_pos.mpr (abs_lt.mp hw).2
  have hb : 0 < b := div_pos (h.be z q hw hs) h1
  have hb' : b * (1 - z) = p * g z - 2 * z * q := div_mul_cancel₀ _ h1.ne'
  have hq : b + l = q := by unfold l; ring
  have ha : g z = supportPlane a b l 1 z := by unfold a supportPlane; ring
  have hg : p * g z = b * (1 + z) + 2 * l * z := by unfold l; linarith only [hb']
  have hp0 := zero_lt_one.trans h.hp
  have hc : Continuous g := continuousOn_univ.mp ((profile_convex h.roc).continuousOn isOpen_univ)
  have hn' : g z + ((p - 2) / p - z) * (b + l) < 0 := by rwa [hq]
  obtain ⟨m, _, _, R, c, hm, hmp, _, _, _, _, _, hR, _, hR0, hd, hpl, hray, hpos, hgap⟩ :=
    comparison_under_contacts h.hp h.strict (profile_rep hp0 h.iso h.hom) hc.continuousOn
      h.strict_profile (endpoint_support h.iso h.hom h.roc) h.be hw (by rw [hq]; exact hs)
      ha hg hn'
  have hj : b + (p - 2) * (b + l) < 0 := by
    have hneg := hn'
    field_simp at hneg
    have ht : (1 - z) * (b + (p - 2) * (b + l)) < 0 := by linarith only [hg, hneg]
    exact neg_of_mul_neg_right ht h1.le
  have hnk : supportPlane a b l 1 ((p - 2) / p) < 0 := by
    rw [ha] at hn'
    unfold supportPlane at hn' ⊢
    linarith only [hn']
  exact Or.inr ⟨a, b, l, m, R, c, hb, hj, hnk, hmp, hm, hR, hR0, hd, ha.symm,
    fun u v hv hu ↦ (hpl u v hv hu).trans (hray u v hv).2,
    fun u v hv ↦ (hray u v hv).1.trans (hray u v hv).2, hpos, hgap⟩

theorem Regular.choose {p z : ℝ} {F : Mat → ℝ} (h : Regular p F) (hz : |z| < 1) :
    TwoForms p F z ∨ TwoForms p (mirror F) (-z) := by
  obtain ⟨q, hq⟩ := support_exists (profile_convex h.roc) z
  by_cases hn : profile F z + ((p - 2) / p - z) * q < 0
  · exact Or.inl (h.moved hz hq hn)
  by_cases hm : profile F z + (-(p - 2) / p - z) * q < 0
  · refine Or.inr (h.mirror_reg.moved (by rwa [abs_neg]) hq.mirror ?_)
    rw [profile_mirror, neg_neg]
    rw [neg_div] at hm
    linarith only [hm]
  left
  left
  refine ⟨profile F z - q * z, q, ?_, by ring, ?_⟩
  · have hp0 := zero_lt_one.trans h.hp
    rw [not_lt] at hn hm
    field_simp at hn hm
    rw [abs_le]
    constructor <;> linarith only [hn, hm]
  intro y hy
  linarith only [hq y hy]

end Paper1
