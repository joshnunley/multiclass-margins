import Pursuit.ClockQuantile
/-! A quantile taking values everywhere in a given compact full set. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology
noncomputable section
namespace Projection.Clock
open Projection.Observation
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {K : Set ℝ}

theorem Window.in_range (d : Window μ) (hK : IsClosed K)
    (h : ∀ᵐ x ∂μ, x ∈ K) (hl : d.l ∈ K) (hr : d.r ∈ K) (t : ℝ) : d.pick t ∈ K := by
  by_cases ht : t < 0
  · have e : d.pick t = d.l := by
      apply le_antisymm
      · exact csInf_le (d.below t) (Or.inr ⟨le_rfl,ht.trans_le (cdf_nonneg μ _)⟩)
      apply le_csInf (d.inhabit t)
      rintro x (hx|hx)
      · rw [mem_singleton_iff] at hx
        exact hx.symm ▸ d.good
      exact hx.1
    exact e.symm ▸ hl
  by_cases he : t < 1
  · by_contra hh
    obtain ⟨b,hb,hb'⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
      ((d.right t).preimage_mem_nhdsWithin (hK.isOpen_compl.mem_nhds hh))
    obtain ⟨y,hy,hy'⟩ := exists_between (lt_min hb he)
    obtain ⟨uy,iy⟩ := lt_min_iff.mp hy'
    have ne : 0 < uniform (Ioc t y) := by
      rw [uniform,Measure.restrict_apply measurableSet_Ioc,inter_eq_self_of_subset_left
        (Ioc_subset_Ioc (le_of_not_gt ht) iy.le),Real.volume_Ioc]
      exact ENNReal.ofReal_pos.mpr (sub_pos.mpr hy)
    have e := d.law.quasiMeasurePreserving.ae h
    exact ne.ne' (measure_eq_zero_iff_ae_notMem.mpr
      (e.mono fun x hx hmem => hb' (show x ∈ Ico t b from
        ⟨hmem.1.le,hmem.2.trans_lt uy⟩) hx))
  have e : d.pick t = d.r := by
    apply le_antisymm (csInf_le (d.below t) (Or.inl rfl))
    apply le_csInf (d.inhabit t)
    rintro x (hx|hx)
    · exact le_of_eq (mem_singleton_iff.mp hx).symm
    exact (he (hx.2.trans_le (cdf_le_one μ x))).elim
  exact e.symm ▸ hr

theorem on_compact (hK : IsCompact K) (h : ∀ᵐ x ∂μ, x ∈ K) :
    ∃ d : Window μ, ∀ t, d.pick t ∈ K := by
  obtain ⟨l,hl⟩ := hK.exists_isLeast h.exists
  obtain ⟨r,hr⟩ := hK.exists_isGreatest h.exists
  let d : Window μ := ⟨l,r,hl.2 hr.1,h.mono fun _ hx => ⟨hl.2 hx,hr.2 hx⟩⟩
  exact ⟨d,d.in_range hK.isClosed h hl.1 hr.1⟩

end Projection.Clock
#print axioms Projection.Clock.Window.in_range
#print axioms Projection.Clock.on_compact
