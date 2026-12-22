import Pursuit.ThreeReplica
import Mathlib.MeasureTheory.Integral.DominatedConvergence
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ}

open scoped Topology

theorem freq_right {p : ℝ → Prop} (hs : s ∈ Ico (0:ℝ) 1)
    (h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), p t) :
    ∃ᶠ t in 𝓝[>] s, p t := by
  intro hn
  obtain ⟨u,hu,hb⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have ht : 0 < volume (Ioo s (min u 1)) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr (lt_min hu hs.2))
  rw [ae_restrict_iff' measurableSet_Ioc,ae_iff] at h
  apply ht.ne'
  refine measure_mono_null ?_ h
  intro t hx hy
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hx.2
  exact hb ⟨hx.1,h₁⟩ (hy ⟨hs.1.trans_lt hx.1,h₂.le⟩)

def Right (q : ℝ → Mat ι) := ∀ t ∈ Ico (0:ℝ) 1, ContinuousWithinAt q (Ioi t) t

theorem right_head (ha : IntegrableOn a (Ioc 0 1)) : Right (head a) := by
  have h : IntegrableOn a (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (f := a) (a := (0:ℝ)) (by finiteness)).mpr ha
  have ht := intervalIntegral.continuousOn_primitive_interval h
  rw [uIcc_of_le zero_le_one] at ht
  have hc : ContinuousOn (head a) (Icc 0 1) :=
    ht.congr (fun _ hv => (intervalIntegral.integral_of_le hv.1).symm)
  intro t ht
  exact (hc t (Ico_subset_Icc_self ht)).mono_of_mem_nhdsWithin
    (mem_of_superset (Ioc_mem_nhdsGT ht.2) (fun _ hx => ⟨ht.1.trans hx.1.le,hx.2⟩))

theorem right_tail (ha : IntegrableOn a (Ioc 0 1)) : Right (tail a) := by
  intro t ht
  have he : tail a =ᶠ[𝓝[>] t] (fun x => tail a 0 - head a x) := by
    filter_upwards [Ioc_mem_nhdsGT ht.2] with u hu
    exact eq_sub_of_add_eq' (split ha ⟨ht.1.trans hu.1.le,hu.2⟩)
  exact (continuousWithinAt_const.sub (right_head ha t ht)).congr_of_eventuallyEq he
    (eq_sub_of_add_eq' (split ha (Ico_subset_Icc_self ht)))

end Projection.Ordered
#print axioms Projection.Ordered.freq_right
#print axioms Projection.Ordered.right_tail
