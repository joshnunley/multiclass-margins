import Pursuit.SignNodes
import Pursuit.LeafSystem
/-! Choose the old leaves from actual independent uniform seeds. The
fresh seed identity uses the joint law of n+1 coordinates. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped unitInterval
noncomputable section
namespace Projection.Clock.Sign
open Projection.Replica

abbrev Seeds := ℕ → I
abbrev iid := Measure.infinitePi (fun _ : ℕ => (volume : Measure I))
abbrev inputs (n : ℕ) := copies (volume : Measure I) (Fin n)
def take (n : ℕ) (z : Seeds) (i : Fin n) := z i

theorem take_law (n : ℕ) : MeasurePreserving (take n) iid (inputs n) := by
  have h := (iIndepFun_infinitePi (P:=fun _ : ℕ => (volume : Measure I))
    (X:=fun _ w => w) (fun _ => measurable_id)).precomp (Fin.val_injective (n:=n))
  have a := h.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply i.val)
  simp only [Measure.infinitePi_map_eval,Measure.infinitePi_eq_pi] at a
  exact ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply i.val),a⟩

theorem extra_law (n : ℕ) :
    MeasurePreserving (fun z : Seeds => (take n z,z n)) iid ((inputs n).prod volume) := by
  have h := (measurePreserving_piFinSuccAbove (fun _ => (volume : Measure I))
    (Fin.last n)).comp (take_law (n+1))
  have l := Measure.measurePreserving_swap.comp h
  convert l using 1
  funext z
  simp [MeasurableEquiv.piFinSuccAbove_apply,Function.comp_def,take]
  rfl

variable {B : Type} [MeasurableSpace B] (μ : Measure B) [IsProbabilityMeasure μ]
abbrev samples := μ.prod iid
abbrev base (r : ℝ) := μ.prod (signs r)

theorem reorder (r : ℝ) :
    MeasurePreserving (fun z : (B × Seeds) × Coins => ((z.1.1,z.2),z.1.2))
      ((samples μ).prod (signs r)) ((base μ r).prod iid) :=
  (measurePreserving_prodAssoc μ (signs r) iid).symm.comp
    (((MeasurePreserving.id μ).prod Measure.measurePreserving_swap).comp
      (measurePreserving_prodAssoc μ iid (signs r)))

theorem bare (n : ℕ) :
    MeasurePreserving (fun w : B × Seeds => (w.1,take n w.2)) (samples μ)
      (μ.prod (inputs n)) := (MeasurePreserving.id μ).prod (take_law n)

theorem sample (n : ℕ) (r : ℝ) :
    MeasurePreserving (fun z : (B × Seeds) × Coins => ((z.1.1,z.2),take n z.1.2))
      ((samples μ).prod (signs r)) ((base μ r).prod (inputs n)) :=
  ((MeasurePreserving.id _).prod (take_law n)).comp (reorder μ r)

theorem more (n : ℕ) :
    MeasurePreserving (fun z : (B × Seeds) × Coins => (((z.1.1,z.2),take n z.1.2),z.1.2 n))
      ((samples μ).prod (signs 0)) (((base μ 0).prod (inputs n)).prod volume) :=
  (measurePreserving_prodAssoc (base μ 0) (inputs n) (volume : Measure I)).symm.comp
    (((MeasurePreserving.id _).prod (extra_law n)).comp (reorder μ 0))

theorem transport {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {a : Measure X} {b : Measure Y} {g : X → Y} (h : MeasurePreserving g a b)
    {F : Y → ℝ} (mf : Measurable F) : (∫ z, F (g z) ∂a) = ∫ z, F z ∂b := by
  rw [← integral_map h.measurable.aemeasurable mf.aestronglyMeasurable,h.map_eq]

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.take_law
#print axioms Projection.Clock.Sign.extra_law
#print axioms Projection.Clock.Sign.sample
#print axioms Projection.Clock.Sign.more
