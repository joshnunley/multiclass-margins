import Pursuit.Triangle
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ}

theorem split (ha : IntegrableOn a (Ioc s 1)) {v : ℝ} (h : v ∈ Icc s 1) :
    (∫ y in Ioc s v, a y) + tail a v = tail a s := by
  have hd : Disjoint (Ioc s v) (Ioc v 1) := disjoint_left.mpr
    fun _ hh hg => hg.1.not_ge hh.2
  exact (setIntegral_union hd measurableSet_Ioc
    (ha.mono_set (Ioc_subset_Ioc_right h.2))
    (ha.mono_set (Ioc_subset_Ioc_left h.1))).symm.trans
      (by rw [Ioc_union_Ioc_eq_Ioc h.1 h.2];rfl)

theorem cross (ha : IntegrableOn a (Ioc s 1)) (hq : IntegrableOn q (Ioc s 1)) :
    IntegrableOn (fun v => tail a v*q v + a v*tail q v) (Ioc s 1) ∧
    (∫ v in Ioc s 1, tail a v*q v + a v*tail q v) = tail a s*tail q s := by
  obtain ⟨h₁,h₂,he⟩ := triangle ha hq
  have h₃ : IntegrableOn (fun v => a v*tail q s) (Ioc s 1) := ha.integrable.mul_const _
  have h : (fun v => tail a v*q v + a v*tail q v) =ᵐ[volume.restrict (Ioc s 1)]
      (fun v => tail a v*q v - a v*(∫ y in Ioc s v, q y) + a v*tail q s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [←split hq (Ioc_subset_Icc_self hv),Matrix.mul_add]
    abel
  refine ⟨((h₁.integrable.sub h₂).add h₃).congr h.symm,?_⟩
  have h₄ : IntegrableOn (fun v => tail a v*q v - a v*(∫ y in Ioc s v, q y)) (Ioc s 1) :=
    h₁.integrable.sub h₂
  rw [integral_congr_ae h,integral_add h₄ h₃,
    integral_sub h₁ h₂,he,sub_self,zero_add,integral_mul_const_of_integrable ha]
  rfl

theorem against_one (ha : IntegrableOn a (Ioc s 1)) :
    IntegrableOn (fun v => tail a v) (Ioc s 1) ∧
    IntegrableOn (fun v => (v-s) • a v) (Ioc s 1) ∧
    (∫ v in Ioc s 1, tail a v) = ∫ v in Ioc s 1, (v-s) • a v := by
  obtain ⟨h₁,h₂,he⟩ := triangle ha
    (integrable_const (μ := volume.restrict (Ioc s 1)) (1:Mat ι))
  simp only [mul_one] at h₁ he
  have h : (fun v => a v*(∫ _ in Ioc s v, (1 : Mat ι))) =ᵐ[volume.restrict (Ioc s 1)]
      (fun v => (v-s) • a v) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
    rw [setIntegral_const,Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hv.1.le),
      Matrix.mul_smul,mul_one]
  exact ⟨h₁,h₂.integrable.congr h,he.trans (integral_congr_ae h)⟩

end Projection.Ordered
#print axioms Projection.Ordered.cross
#print axioms Projection.Ordered.against_one
