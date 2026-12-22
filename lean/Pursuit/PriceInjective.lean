import Pursuit.PriceZero
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem injective {f : Curves ι} (hf : Path f) (rf : Right f) (hz : head f 1 = 0)
    (he : ∀ s ∈ Ioo (0:ℝ) 1, H f s = 0) : ∀ s ∈ Ico (0:ℝ) 1, f s = 0 := by
  have hk (t) (ht : t ∈ Ioo (0:ℝ) 1) : head f t = t • f t := by
    have e := he t ht
    rw [H,hz,zero_sub,neg_add_eq_zero] at e
    exact e
  let K (t : ℝ) := t⁻¹ • head f t
  have hder (t) (ht : t ∈ Ioo (0:ℝ) 1) : HasDerivWithinAt K 0 (Ici t) t := by
    have d := ((hasDerivWithinAt_id t (Ici t)).inv ht.1.ne').smul
      (deriv hf rf (Ioo_subset_Ico_self ht))
    refine d.congr_deriv ?_
    simp only [hk t ht,Pi.inv_apply,id_eq,smul_smul,← add_smul]
    rw [show t⁻¹ + -1 / t ^ 2 * t = 0 by field_simp [ht.1.ne'];ring,zero_smul]
  have hi (s) (hs : s ∈ Ioo (0:ℝ) 1) : f s = 0 := by
    have hcont : ContinuousOn K (Icc s 1) :=
      (continuousOn_id.inv₀ (fun _ h => (hs.1.trans_le h.1).ne')).smul
        ((cont hf).mono (Icc_subset_Icc_left hs.1.le))
    have e := norm_image_sub_le_of_norm_deriv_right_le_segment (C:=0) hcont
      (fun _ ht => hder _ ⟨hs.1.trans_le ht.1,ht.2⟩)
      (fun _ _ => by simp) 1 (right_mem_Icc.mpr hs.2.le)
    simpa [K,hz,hk s hs,inv_smul_smul₀ hs.1.ne'] using e
  intro s hs
  exact tendsto_nhds_unique_of_eventuallyEq (rf _ hs).tendsto tendsto_const_nhds
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs.2)).mono fun _ ht =>
      hi _ ⟨hs.1.trans_lt ht.1,ht.2⟩)

end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.injective
