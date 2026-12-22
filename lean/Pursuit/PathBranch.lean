import Pursuit.PathLaw
/-! Independence of the bare realization and all annotated paths above a
new node. Also identify the shared-child and distinct-child laws. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Path
variable {P X A B J : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] {s t : ℝ}
  [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
  [Nonempty A] [Nonempty B] [Nonempty X] {d : Family (P × X) A B t}
  {u : Bool} {H : (P × X) × A → Labels J} {ℓ : J → J → ℕ}
  {y : One (P × X)} {q : Pair (P × X)}
  (h : Level d s) (D : Sorter (X × A)) (src : Rank.Source s) (p : P)

abbrev chain (u : Bool) := transition h u p ⊗ₘ atParent (tree d u) p

include src in
theorem points (u : Bool) :
    MeasurePreserving (fun z : Cloud (X × A) => fun i => (z i).1)
      (tree (build h D) u p) (Rank.seq (chain h p u)) := by
  have : IsProbabilityMeasure ((tree (build h D) u p).map logs) :=
    Measure.isProbabilityMeasure_map Rank.unpack_meas.fst.aemeasurable
  exact measurePreserving_snd.comp (Rank.product src h.pos (process h u D p))

include src in
theorem single (u : Bool) (i : ℕ) :
    MeasurePreserving (fun z : Cloud (X × A) => (z i).1)
      (tree (build h D) u p) (chain h p u) := by
  have r : MeasurePreserving (fun z : ℕ → X × A => z i)
      (Rank.seq (chain h p u)) (chain h p u) :=
    ⟨measurable_pi_apply i,Measure.infinitePi_map_eval _ i⟩
  exact r.comp (points h D src p u)

def atMark (p : P) (H : (P × X) × A → Labels J) (a : X × A) := H ((p,a.1),a.2)
omit [StandardBorelSpace A] [StandardBorelSpace X] [Nonempty A] [Nonempty X] in
theorem atMark_meas (m : Measurable H) : Measurable (atMark p H) :=
  m.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)

def unroll (z : ℕ → Labels J) : Labels (ℕ × J) := fun i => z i.1 i.2
theorem unroll_meas : Measurable (unroll (J:=J)) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.2).comp (measurable_pi_apply i.1)

include src in
theorem branch (r : Law d u ℓ H y q) :
    MeasurePreserving (fun z => ((build h D).forget z,extend H (p,z))) (tree (build h D) u p)
      ((build h D).bare.prod ((tree (build h D) u p).map (fun z => extend H (p,z)))) := by
  let G := atMark p H
  have m : Measurable G := atMark_meas p r.meas
  let μ := (chain h p u).map G
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map m.aemeasurable
  have a : MeasurePreserving (fun z => (d.forget z.2,G z)) (chain h p u) (d.bare.prod μ) :=
    mix d.measurable m (fun x => r.separate (p,x))
  have b := Rank.separate (g:=G) (f:=fun z => d.forget z.2) src h.pos (process h u D p) h.unmarked a
  have mp : MeasurePreserving (unroll (J:=J)) (Rank.seq μ) ((Rank.seq μ).map unroll) :=
    ⟨unroll_meas,rfl⟩
  have c : MeasurePreserving (fun z => ((build h D).forget z,extend H (p,z)))
      (tree (build h D) u p) ((build h D).bare.prod ((Rank.seq μ).map unroll)) :=
    ((MeasurePreserving.id _).prod mp).comp b
  have e : ((tree (build h D) u p).map (fun z => extend H (p,z))) = (Rank.seq μ).map unroll :=
    (measurePreserving_snd.comp c).map_eq
  rw [e]
  exact c

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.points
#print axioms Projection.Cascade.Path.single
#print axioms Projection.Cascade.Path.branch
