import Pursuit.RankBuild
/-! Extract a component of every child mark that is independent
of the projected child. The output keeps the full bare tree. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade.Rank
variable {A B X : Type} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {κ : Measure A} {β : Measure B} {ν : Measure X}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure β] [IsProbabilityMeasure ν]

theorem unzip : MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow B X ℕ)
    (seq (β.prod ν)) ((seq β).prod (seq ν)) := by
  suffices MeasurePreserving (MeasurableEquiv.arrowProdEquivProdArrow B X ℕ).symm
      ((seq β).prod (seq ν)) (seq (β.prod ν)) from this.symm
  let g := (MeasurableEquiv.arrowProdEquivProdArrow B X ℕ).symm
  refine ⟨g.measurable,?_⟩
  apply IsProjectiveLimit.unique _ (Measure.isProjectiveLimit_infinitePi
    (fun _ : ℕ => β.prod ν))
  intro u
  have b : MeasurePreserving (u.restrict (π:=fun _ => B))
      (seq β) (Measure.pi (fun _ : u => β)) :=
    ⟨u.measurable_restrict,Measure.infinitePi_map_restrict _⟩
  have x : MeasurePreserving (u.restrict (π:=fun _ => X))
      (seq ν) (Measure.pi (fun _ : u => ν)) :=
    ⟨u.measurable_restrict,Measure.infinitePi_map_restrict _⟩
  rw [Measure.map_map u.measurable_restrict g.measurable]
  exact ((measurePreserving_arrowProdEquivProdArrow B X u (fun _ => β) (fun _ => ν)).symm.comp
    (b.prod x)).map_eq

def pack (u : (ℕ → ℝ) × (ℕ → B)) : Cloud B := fun i => (u.2 i,u.1 i)
variable [StandardBorelSpace A] [Nonempty A] [StandardBorelSpace B] [Nonempty B]
    {s : ℝ} {μ : Measure (Cloud A)} {η : Measure (Cloud B)}
    (d : Source s) (hs : 0 < s)

include hs in
theorem packed (k : Process s β η) :
    MeasurePreserving pack ((d.χ.map logs).prod (seq β)) η := by
  have m : Measurable (pack (B:=B)) := by unfold pack; fun_prop
  refine ⟨m,?_⟩
  rw [← (independent d hs k).map_eq,Measure.map_map m unpack_meas]
  exact Measure.map_id

include hs d in
theorem separate {f : A → B} {g : A → X} (h : Process s κ μ) (k : Process s β η)
    (m : MeasurePreserving (fun z => (f z,g z)) κ (β.prod ν)) :
    MeasurePreserving (fun z => (remap f z,fun i => g (z i).1)) μ (η.prod (seq ν)) := by
  have a := ((MeasurePreserving.id _).prod (unzip.comp (copies_mp m))).comp (independent d hs h)
  have b := (measurePreserving_prodAssoc _ _ _).symm.comp a
  exact ((packed d hs k).prod (MeasurePreserving.id _)).comp b

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.unzip
#print axioms Projection.Cascade.Rank.packed
#print axioms Projection.Cascade.Rank.separate
