import Pursuit.WeakSupport
/-! Every old edge has law ν. No exchangeability assumption is needed
once the GG insertion rules and symmetry are known. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Clock
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {R : Ω → Table} {c : ℝ} {ν : Measure ℝ} (h : GG μ R ν c)

include h
omit [IsProbabilityMeasure μ] in
theorem GG.liftLaw (m : Measurable R) : GG (μ.map R) id ν c := by
  refine ⟨fun n => (Weak.cut_cont n).measurable,?_,?_⟩
  · exact (ae_map_iff m.aemeasurable (measurableSet_setOfPred.mpr
      (Weak.similarity_meas c))).mpr h.similarity
  intro n A a i E e
  have g : Measurable (panels (id : Table → Table) n) := (Weak.cut_cont n).measurable
  have u : MeasurableSet {w : Table | panels id n w ∈ A ∧ id w i n ∈ E} :=
    (g a).inter (((measurable_pi_apply n).comp (measurable_pi_apply i.val)) e)
  rw [Measure.map_apply m u,Measure.map_map g m]
  exact h.insert n A a i E e

theorem GG.edge_mass {E : Set ℝ} (e : MeasurableSet E) (i n : ℕ) (hi : i < n) :
    μ {w | R w i n ∈ E} = ν E := by
  induction n using Nat.strong_induction_on generalizing i with
  | h n ih =>
    let z : Fin n := ⟨i,hi⟩
    let p := μ.map (panels R n)
    have hp : IsProbabilityMeasure p := Measure.isProbabilityMeasure_map (h.meas n).aemeasurable
    have a := h.insert n univ MeasurableSet.univ z E e
    change _ = sectionMass p univ z E ν at a
    simp only [mem_univ,true_and,sectionMass,measure_univ,one_mul,univ_inter] at a
    have q (j : Fin n) (ne : z ≠ j) : p {y | y (z,j) ∈ E} = ν E := by
      have f : MeasurableSet {y : Square n | y (z,j) ∈ E} := measurable_pi_apply _ e
      rw [show p = μ.map (panels R n) from rfl,Measure.map_apply (h.meas _) f]
      change μ {w | R w i j ∈ E} = _
      rcases lt_or_gt_of_ne (show i ≠ j.val from fun h => ne (Fin.ext h)) with v|v
      · exact ih _ j.isLt i v
      refine Eq.trans (measure_congr ?_) (ih _ hi j.val v)
      filter_upwards [h.similarity] with w hw
      exact congrArg (fun y => y ∈ E) (hw.symm i j.val)
    have hn : (n:ℝ≥0∞) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hi))
    apply (ENNReal.mul_right_inj hn (ENNReal.natCast_ne_top n)).mp
    refine a.trans ?_
    have b : ν E = ∑ j : Fin n, if z = j then ν E else 0 := by simp
    conv => lhs; lhs; rw [b]
    rw [← Finset.sum_add_distrib]
    have r := Finset.sum_congr (s₁:=Finset.univ) (s₂:=Finset.univ) rfl
      (fun j (_ : j ∈ Finset.univ) => show
        (if z = j then ν E else 0) + (if z = j then 0 else p {y | y (z,j) ∈ E}) = ν E
        from by by_cases hj : z = j; · simp [hj]
                simp [hj,q j hj])
    simpa using r

theorem GG.edges (i j : ℕ) (ne : i ≠ j) :
    MeasurePreserving (fun w => R w i j) μ ν := by
  have m := Sign.measurable_edge h.meas i j
  refine ⟨m,?_⟩
  ext E e
  rw [Measure.map_apply m e]
  rcases lt_or_gt_of_ne ne with l|l
  · exact h.edge_mass e i j l
  refine Eq.trans (measure_congr ?_) (h.edge_mass e j i l)
  filter_upwards [h.similarity] with w hw
  exact congrArg (fun y => y ∈ E) (hw.symm i j)

end Projection.Clock
#print axioms Projection.Clock.GG.liftLaw
#print axioms Projection.Clock.GG.edges
