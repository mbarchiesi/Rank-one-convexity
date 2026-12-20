import Paper1.GlueQC
import Paper1.RayShape
import Paper1.RayError
import Paper1.AffineQC
import Paper1.PowerQC
import Paper1.ConeContact
import Paper1.DenseQC

/-! The two supporting integrands and the forward implication of Theorem 1.1.
Approximate a single ray by shrinking the inner plane. Neither an integral at
the singular endpoint nor differentiability of the original profile is needed. -/

noncomputable section
open Set Filter
open scoped Matrix.Norms.Frobenius Topology
namespace Paper1

theorem ray_cqc (ha : DiskQC) {p : ℝ} (hp : 1 < p) (m : ℝ) (hm : 0 < m * (p - 2)) :
    CQC (onCone (ray p m)) := by
  let R (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hR (n : ℕ) : 0 < R n := by unfold R; positivity
  let G (n : ℕ) := onCone (glue p (m * ((p - 2) / p) * R n ^ p) 0
    (-m * R n ^ (p - 2)) m (R n) 0)
  have hc (n : ℕ) : CQC (G n) := by
    obtain ⟨hz, hd, hg⟩ := ray_interface hp hm (hR n)
    exact ⟨glue_continuous hp hg, glue_qc ha hp le_rfl hm (hR n) hz hd hg⟩
  have hr := ray_continuous hp m
  refine ⟨hr, qc_limit (G := G) hr (fun n ↦ (hc n).1) (fun n ↦ (hc n).2) ?_⟩
  intro K _ ε hε
  have hp0 := zero_lt_one.trans hp
  have hlim : Tendsto R atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpow : Tendsto (fun n ↦ R n ^ p) atTop (𝓝 ((0 : ℝ) ^ p)) :=
    (Real.continuous_rpow_const hp0.le).continuousAt.tendsto.comp hlim
  have hb := hpow.const_mul (2 * |m| * (|(p - 2) / p| + 1))
  rw [Real.zero_rpow hp0.ne', mul_zero] at hb
  filter_upwards [hb.eventually (gt_mem_nhds hε)] with n hn
  intro A _
  exact (ray_error (m := m) hp (hR n) (moduli_bound A)).trans (le_of_lt hn)

theorem TwoForms.qc (ha : DiskQC) {p z : ℝ} {F : Mat → ℝ} (h : TwoForms p F z)
    (hr : Regular p F) : QcContact F z := by
  rcases h with ⟨C, q, hk, he, hl⟩ | ⟨a, b, l, m, R, c, d⟩
  · exact affine_contact hr (affine_of_rays ha hr.hp (power_qc ha hr.hp)
      (ray_cqc ha hr.hp) hk) he hl
  · have hR := zero_lt_one.trans d.hR
    have hd := d.hd
    rw [comparison_slope hR] at hd
    exact moved_contact hr ⟨glue_continuous hr.hp d.gap,
      glue_qc ha hr.hp d.hb.le d.hm hR d.hz hd d.gap⟩ d

theorem Regular.qc (ha : DiskQC) {p : ℝ} {F : Mat → ℝ} (hr : Regular p F) :
    MorreyQC F := by
  apply qc_dense interior_dense hr.continuous
  intro A hA
  apply QcContact.rescale hr.hom A hA
  rcases hr.choose (normalize_moduli A hA).2.2.2 with h | h
  · exact h.qc ha hr
  · exact (h.qc ha hr.mirror_reg).reflect

theorem forward (ha : DiskQC) : TargetROCtoQC := by
  intro p F hp hc hi hh hr
  let G (n : ℕ) := perturb p (1 / ((n : ℝ) + 1)) F
  have hG (n : ℕ) : Regular p (G n) := perturb_regular hp hc hi hh hr (by positivity)
  exact qc_limit hc (fun n ↦ (hG n).continuous) (fun n ↦ (hG n).qc ha)
    (perturb_converges hp F)

end Paper1
