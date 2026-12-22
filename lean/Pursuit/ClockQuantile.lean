import Pursuit.ClockLaw
import Mathlib.Probability.CDF
/-! Strict quantiles give the right-continuous convention at every jump
of a compactly supported law, including atoms and the left endpoint. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
noncomputable section
namespace Projection.Clock
open Projection.Observation

structure Window (μ : Measure ℝ) where
  l : ℝ
  r : ℝ
  good : l ≤ r
  whole : ∀ᵐ x ∂μ, x ∈ Icc l r

namespace Window
variable {μ : Measure ℝ} (d : Window μ)

def cuts (t : ℝ) := {d.r} ∪ {x | d.l ≤ x ∧ t < cdf μ x}

def pick (t : ℝ) := sInf (d.cuts t)

theorem inhabit (t : ℝ) : (d.cuts t).Nonempty := ⟨d.r,Or.inl rfl⟩

theorem below (t : ℝ) : BddBelow (d.cuts t) := by
  refine ⟨d.l,?_⟩
  rintro x (hx|hx)
  · rw [mem_singleton_iff] at hx
    exact hx.symm ▸ d.good
  exact hx.1

theorem mono : Monotone d.pick := by
  intro a b h
  apply csInf_le_csInf (d.below a) (d.inhabit b)
  rintro x (hx|hx)
  · exact Or.inl hx
  exact Or.inr ⟨hx.1,h.trans_lt hx.2⟩

theorem right (t : ℝ) : ContinuousWithinAt d.pick (Ici t) t := by
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact hx.trans_le (d.mono hs)
  intro x hx
  obtain ⟨y,hy,he⟩ := exists_lt_of_csInf_lt (d.inhabit t) hx
  rcases hy with h|h
  · exact Eventually.of_forall fun s => lt_of_le_of_lt (csInf_le (d.below s) (Or.inl h)) he
  have hv : ∀ᶠ s in 𝓝[≥] t, s < cdf μ y :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h.2)
  exact hv.mono fun s hs => lt_of_le_of_lt (csInf_le (d.below s) (Or.inr ⟨h.1,hs⟩)) he

theorem score : Score d.pick :=
  ⟨d.mono.measurable,d.mono.monotoneOn _,fun s _ => (d.right s).mono Ioi_subset_Ici_self⟩

variable [IsProbabilityMeasure μ]
theorem top : cdf μ d.r = 1 := by
  rw [cdf_eq_real,measureReal_def,show μ (Iic d.r) = 1 from
    (measure_congr (show Iic d.r =ᵐ[μ] univ from
      d.whole.mono fun _ h => propext ⟨fun _ => trivial,fun _ => h.2⟩)).trans measure_univ,
      ENNReal.toReal_one]

theorem at_cut {t x : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hx : t < cdf μ x) : d.pick t ≤ x := by
  apply csInf_le (d.below t)
  refine Or.inr ⟨?_,hx⟩
  by_contra! p
  have e : μ (Iic x) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (d.whole.mono fun y h => not_le_of_gt (p.trans_le h.1))
  rw [cdf_eq_real,measureReal_def,e,ENNReal.toReal_zero] at hx
  exact hx.not_ge ht.1

theorem sandwich {t x : ℝ} (ht : t ∈ Ico (0:ℝ) 1) (hx : d.pick t ≤ x) : t ≤ cdf μ x := by
  by_contra! h
  obtain ⟨z,hz,he⟩ := mem_nhdsGE_iff_exists_Ico_subset.mp
    (((cdf μ).right_continuous x).tendsto (gt_mem_nhds h))
  obtain ⟨y,hy,hyz⟩ := exists_lt_of_csInf_lt (d.inhabit t) (hx.trans_lt hz)
  have l : cdf μ y < t := by
    rcases le_total y x with hl|hl
    · exact lt_of_le_of_lt (monotone_cdf μ hl) h
    exact he ⟨hl,hyz⟩
  rcases hy with hy|hy
  · rw [mem_singleton_iff] at hy
    rw [hy,d.top] at l
    exact l.not_ge ht.2.le
  exact hy.2.not_ge l.le

theorem law : MeasurePreserving d.pick uniform μ := by
  refine ⟨d.mono.measurable,Measure.ext_of_Iic _ _ fun x => ?_⟩
  rw [Measure.map_apply d.mono.measurable measurableSet_Iic]
  have e : d.pick ⁻¹' Iic x =ᵐ[uniform] Iic (cdf μ x) := by
    have h : ∀ᵐ t ∂uniform, t ≠ cdf μ x := ae_restrict_of_ae (by simp [ae_iff])
    filter_upwards [inside,h] with t ht hn
    exact propext ⟨d.sandwich ht,fun p => d.at_cut ht (lt_of_le_of_ne p hn)⟩
  rw [measure_congr e,uniform,Measure.restrict_apply measurableSet_Iic,
    show Iic (cdf μ x) ∩ Ioc (0:ℝ) 1 = Ioc 0 (cdf μ x) by
      ext t
      exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,h.2.trans (cdf_le_one μ x)⟩⟩,
    Real.volume_Ioc,sub_zero,ofReal_cdf]

end Window
end Projection.Clock
#print axioms Projection.Clock.Window.score
#print axioms Projection.Clock.Window.law
