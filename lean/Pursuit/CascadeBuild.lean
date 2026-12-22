import Pursuit.CascadeFamily
/-! Exact finite-depth induction, including the whole unmarked tree
distribution and the pathwise normalizer factor. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {P X A B : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] {s t : ℝ}
  {d : Family (P × X) A B t}

def collapse (d : Family (P × X) A B t) (x : Cloud (X × A)) :=
  remap (fun z => d.forget z.2) x

def renewal (h : Level d s) (D : Sorter (X × A)) (p : P) :=
  update D (fiber (fun x => d.relabel (p,x)))
    (fun z => d.energy (p,z.1)) (recursion s h.mark d.energy p)

theorem renewal_meas (h : Level d s) (D : Sorter (X × A)) :
    Measurable (Function.uncurry (renewal h D)) := by
  have hf : Measurable (Function.uncurry (fun p (z : X × A) => d.energy (p,z.1))) :=
    d.me.comp (measurable_fst.prodMk measurable_snd.fst)
  have ht : Measurable (Function.uncurry (fun p => fiber (fun x => d.relabel (p,x)))) :=
    measurable_snd.fst.prodMk
      (d.mr.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk measurable_snd.snd))
  exact D.parameterized (recursion_meas s h.mark d.me) hf ht

variable [StandardBorelSpace X] [StandardBorelSpace A] [StandardBorelSpace B]
    [Nonempty X] [Nonempty A] [Nonempty B]

omit [StandardBorelSpace B] [Nonempty B] in
theorem renew (h : Level d s) (D : Sorter (X × A)) (p : P) :
    Carries (h.first p) (h.last p) (renewal h D p) (branchSum d.weighted p)
      (fun x => total (collapse d x) d.mass) (fun _ => recursion s h.mark d.energy p) ∧
    Reorder (h.first p) (fun x i => (((x i).1.1, d.relabel (p,(x i).1.1) (x i).1.2),
      (x i).2 + delta s (h.mark p) (fun z => d.energy (p,z)) (x i).1.1))
        (renewal h D p) := by
  refine parent (T:=fun x => d.relabel (p,x)) (w:=below d.weighted p)
    (v:=fun z => d.mass (d.forget z.2)) (h.lt.trans_le d.cap)
    (h.fin p) D (h.prior p) (h.post p) ?_ ?_ ?_ ?_
  · exact d.mr.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  · exact d.mw.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  · exact d.moments.meas.comp (d.measurable.comp measurable_snd)
  · exact Eventually.of_forall fun x => d.transfer (p,x)

def build (h : Level d s) (D : Sorter (X × A)) :
    Family P (Cloud (X × A)) (Cloud B) s where
  cap := (h.lt.trans_le d.cap).le
  original := h.first
  tilted := h.last
  bare := h.weights
  forget := collapse d
  measurable := measurable_pi_lambda _ fun i =>
    (d.measurable.comp (measurable_pi_apply i).fst.snd).prodMk (measurable_pi_apply i).snd
  old_law := fun p => tree_projection h.pos (h.prior p) h.unmarked
    (forget_parent d.forget d.measurable (Eventually.of_forall fun x => d.old_law (p,x)))
  new_law := fun p => by
    have := (h.fin p).probability
    exact tree_projection h.pos (h.post p) h.unmarked
      (forget_parent d.forget d.measurable (Eventually.of_forall fun x => d.new_law (p,x)))
  mass := fun x => total x d.mass
  moments := d.moments.parent h.pos h.lt d.cap h.unmarked
  weighted := branchSum d.weighted
  mw := branchSum_meas d.mw
  energy := recursion s h.mark d.energy
  me := recursion_meas s h.mark d.me
  relabel := renewal h D
  mr := renewal_meas h D
  transfer := fun p => (renew h D p).1

end Projection.Cascade
#print axioms Projection.Cascade.renewal_meas
#print axioms Projection.Cascade.renew
#print axioms Projection.Cascade.build
