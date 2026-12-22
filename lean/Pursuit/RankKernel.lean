import Pursuit.RankProduct
/-! A history-dependent marked process is constructed measurably
from the auxiliary diffuse process at the same branching parameter. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Projection.Cascade.Rank

variable {A P : Type} [MeasurableSpace A] [MeasurableSpace P]
    {s : ℝ} (d : Source s) {κ : Measure A} {g : Circle → A}

theorem Source.transformed (e : MeasurePreserving g Haar κ) :
    Process s κ (d.χ.map (remap g)) := by
  have h : PPP d.χ (intensity s κ) (remap g) := d.proc.ppp.move (push_law e s)
  have m : Measurable (remap g) := measurable_pi_lambda _ h.meas
  refine ⟨⟨fun j => measurable_pi_apply j,?_⟩,?_⟩
  · intro I _ t mt ft dt
    have c : Measurable (counts t) := measurable_pi_lambda _ fun i =>
      count_meas (fun j => measurable_pi_apply j) (mt i)
    change (d.χ.map (remap g)).map (counts t) = _
    rw [Measure.map_map c m]
    exact h.bins t mt ft dt
  exact (ae_map_iff m.aemeasurable (measurable_ranked A)).mpr d.proc.sorted

variable [Nonempty A] [StandardBorelSpace A]

include d in
theorem Source.clouds (K : Kernel P A) [IsMarkovKernel K] :
    ∃ D : Kernel P (Cloud A), IsMarkovKernel D ∧ ∀ p, Process s (K p) (D p) := by
  obtain ⟨g,m,e⟩ := K.exists_measurable_map_eq_unitInterval
  let f := fun p => g p ∘ unit
  have t (p) : MeasurePreserving (f p) Haar (K p) :=
    (show MeasurePreserving (g p) volume (K p) from
      ⟨m.comp measurable_prodMk_left,e p⟩).comp unit_mp
  let h := fun p => remap (f p)
  have mh : Measurable (Function.uncurry h) := by
    exact measurable_pi_lambda _ fun j =>
      (m.comp (measurable_fst.prodMk (unit_mp.measurable.comp
        ((measurable_pi_apply j).comp measurable_snd).fst))).prodMk
        ((measurable_pi_apply j).comp measurable_snd).snd
  have q (p) : Measurable (h p) := mh.comp measurable_prodMk_left
  let D : Kernel P (Cloud A) := ⟨fun p => d.χ.map (h p),by
    apply Measure.measurable_of_measurable_coe
    intro S hS
    simp_rw [Measure.map_apply (q _) hS]
    exact measurable_measure_prodMk_left (mh hS)⟩
  exact ⟨D,⟨fun p => Measure.isProbabilityMeasure_map (q p).aemeasurable⟩,
    fun p => d.transformed (t p)⟩

include d in
theorem Source.bare (κ : Measure A) [IsProbabilityMeasure κ] :
    ∃ μ : Measure (Cloud A), IsProbabilityMeasure μ ∧ Process s κ μ := by
  obtain ⟨g,e⟩ := realizes κ
  have m : Measurable (remap g) :=
    measurable_pi_lambda _ (d.proc.ppp.move (push_law e s)).meas
  exact ⟨_,Measure.isProbabilityMeasure_map m.aemeasurable,d.transformed e⟩

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.Source.transformed
#print axioms Projection.Cascade.Rank.Source.clouds
#print axioms Projection.Cascade.Rank.Source.bare
