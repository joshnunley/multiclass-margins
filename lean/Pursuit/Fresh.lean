import Pursuit.Shared
/-! Move both types of fresh randomness inside the old replica expectation.
The integrability needed for the permutation follows from the untilted test. -/
open MeasureTheory Filter
noncomputable section
namespace Projection.Replica

theorem regroup {A B C D : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace C] [MeasurableSpace D]
    (a : Measure A) (b : Measure B) (c : Measure C) (d : Measure D)
    [SFinite a] [SFinite b] [SFinite c] [SFinite d] :
    MeasurePreserving (fun z : (A × B) × (C × D) => ((z.1.1,z.2.1),(z.1.2,z.2.2)))
      ((a.prod b).prod (c.prod d)) ((a.prod c).prod (b.prod d)) := by
  have h : MeasurePreserving (Prod.swap : B × C → C × B) (b.prod c) (c.prod b) :=
    Measure.measurePreserving_swap
  have h₁ := (measurePreserving_prodAssoc c b d).comp
    ((h.prod (MeasurePreserving.id d)).comp (measurePreserving_prodAssoc b c d).symm)
  exact (measurePreserving_prodAssoc a c (b.prod d)).symm.comp
    (((MeasurePreserving.id a).prod h₁).comp (measurePreserving_prodAssoc a b (c.prod d)))

namespace System
variable {l u B : ℝ} {m : ℕ} (s : System l u)
abbrev past (I : Type) [Fintype I] := s.old.prod (copies s.seeds I)
abbrev innovations (I : Type) [Fintype I] := s.shared.prod (copies s.final I)
abbrev Past (I : Type) := s.D × (I → s.X)
abbrev New (I : Type) := s.Y × (I → s.V)

def join (I : Type) : (s.Past I × s.New I) ≃ᵐ (s.Worlds × (I → s.Seed)) where
  toFun z := ((z.1.1,z.2.1),fun i => (z.1.2 i,z.2.2 i))
  invFun z := ((z.1.1,fun i => (z.2 i).1),(z.1.2,fun i => (z.2 i).2))
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := by
    change Measurable (fun z : s.Past I × s.New I => ((z.1.1,z.2.1),fun i => (z.1.2 i,z.2.2 i)))
    fun_prop
  measurable_invFun := by
    change Measurable (fun z : s.Worlds × (I → s.Seed) => ((z.1.1,fun i => (z.2 i).1),(z.1.2,fun i => (z.2 i).2)))
    fun_prop

theorem join_law (I : Type) [Fintype I] :
    MeasurePreserving (s.join I) ((s.past I).prod (s.innovations I))
      (s.noise.prod (copies s.base I)) := by
  have hi := (measurePreserving_arrowProdEquivProdArrow s.X s.V I
    (fun _ => s.seeds) (fun _ => s.final)).symm
  exact ((MeasurePreserving.id s.noise).prod hi).comp
    (regroup s.old (copies s.seeds I) s.shared (copies s.final I))

variable {s} {F : s.Test m}

theorem Control.fresh_int (h : s.Control F B) (k : ℕ) :
    Integrable (Function.uncurry (s.fresh F k))
      (s.noise.prod (copies s.base (Fin m ⊕ Fin k))) := by
  let ν := copies s.base (Fin k)
  have hp := (MeasurePreserving.id s.noise).prod
    (measurePreserving_sumPiEquivProdPi (fun _ : Fin m ⊕ Fin k => s.base))
  have hi := ((measurePreserving_prodAssoc s.noise (copies s.base (Fin m)) ν).symm.comp
    hp).integrable_comp_of_integrable (h.int.comp_fst ν)
  exact hi.mul_bdd s.weights_meas.aestronglyMeasurable
    (Eventually.of_forall fun z => s.weights_bd z.1 z.2)

def block (s : System l u) (F : s.Test m) (k : ℕ) (x : s.Past (Fin m ⊕ Fin k))
    (y : s.New (Fin m ⊕ Fin k)) :=
  s.fresh F k (x.1,y.1) (fun i => (x.2 i,y.2 i))

theorem Control.block_int (h : s.Control F B) (k : ℕ) :
    Integrable (Function.uncurry (s.block F k))
      ((s.past (Fin m ⊕ Fin k)).prod (s.innovations (Fin m ⊕ Fin k))) :=
  (s.join_law _).integrable_comp_of_integrable (h.fresh_int k)

theorem condition (h : s.Control F B) (k : ℕ) :
    (s.row h).E (fun x => x^k) =
      ∫ x, ∫ y, s.block F k x y ∂s.innovations (Fin m ⊕ Fin k)
        ∂s.past (Fin m ⊕ Fin k) := by
  rw [shared_expansion]
  erw [← integral_prod _ (h.fresh_int k),← (s.join_law _).integral_comp',
    ← integral_prod _ (h.block_int k)]
  rfl

end System
end Projection.Replica
#print axioms Projection.Replica.regroup
#print axioms Projection.Replica.System.join_law
#print axioms Projection.Replica.System.Control.fresh_int
#print axioms Projection.Replica.System.condition
