import Pursuit.LeafTree
/-! Summing over actual leaf indices reproduces both recursive masses.
The unmarked path weights depend only on the bare tree. -/
open MeasureTheory ProbabilityTheory Set Filter
noncomputable section
namespace Projection.Cascade
variable {P V A B X J : Type} [MeasurableSpace P] [MeasurableSpace V]
    [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]
    {c s t : ℝ} {ν : Measure V} [IsProbabilityMeasure ν]

theorem Family.positive (d : Family P A B t) (p : P) :
    ∀ᵐ a ∂d.original p, 0 < d.weighted p a := by
  have e := ((d.new_law p).comp (d.transfer p).transport).quasiMeasurePreserving.ae d.moments.pos
  filter_upwards [(d.transfer p).relation,e] with a ha he
  exact ha.symm ▸ mul_pos (Real.exp_pos _) he

theorem leafValue_meas {f : J → (P × A) × V → ℝ} {i : J} (h : Measurable (f i)) :
    Measurable (leafValue ν f i) :=
  h.exp.stronglyMeasurable.integral_prod_right.measurable

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
  [Nonempty A] [Nonempty B] [Nonempty X] [Countable J]
  {d : Family (P × X) A B t} {w : J → B → ℝ} {f : J → ((P × X) × A) × V → ℝ}

theorem Valid.old_sum (z : Valid ν c d w f) (h : Level d s) (D : Sorter (X × A)) (p : P) :
    ∀ᵐ a ∂(build h D).original p,
      (∑' i, paths w i ((build h D).forget a) * leafValue ν (scores f) i (p,a)) =
        (build h D).weighted p a := by
  have m : Measurable (below d.weighted p) := d.mw.comp
    ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
  have q : Measurable (fun y : X × A => ∑' i,
      w i (d.forget y.2) * leafValue ν f i ((p,y.1),y.2)) :=
    Measurable.tsum fun i => ((z.m i).comp (d.measurable.comp measurable_snd)).mul
      ((leafValue_meas (z.mf i)).comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd))
  have a := all_marks h.pos (h.prior p).ppp (measurableSet_eq_fun q m)
    (Measure.ae_compProd_of_ae_ae (measurableSet_eq_fun q m)
      (Eventually.of_forall fun x => z.old (p,x)))
  have b := all_marks h.pos (h.prior p).ppp (measurableSet_lt measurable_const m)
    (Measure.ae_compProd_of_ae_ae (measurableSet_lt measurable_const m)
      (Eventually.of_forall fun x => d.positive (p,x)))
  filter_upwards [(build h D).positive p,a,b] with y hy ha hb
  refine flatten (a:=fun i => Real.exp (y i).2 * below d.weighted p (y i).1)
    (fun i => mul_nonneg (mul_nonneg (Real.exp_pos _).le (z.nonneg _ _))
      (integral_nonneg (fun _ => (Real.exp_pos _).le)))
    (fun i => mul_pos (Real.exp_pos _) (hb i)) hy (fun i => ?_) rfl
  rw [← show (∑' j, w j (d.forget (y i).1.2) * leafValue ν f j ((p,(y i).1.1),(y i).1.2))
    = below d.weighted p (y i).1 from ha i,←tsum_mul_left]
  exact tsum_congr fun j => mul_assoc _ _ _

theorem Valid.node (z : Valid ν c d w f) (h : Level d s) (D : Sorter (X × A)) :
    Valid ν c (build h D) (paths w) (scores f) where
  nonneg := fun _ _ => mul_nonneg (Real.exp_pos _).le (z.nonneg _ _)
  m := fun i => (measurable_pi_apply i.1).snd.exp.mul ((z.m i.2).comp (measurable_pi_apply i.1).fst)
  bare := by
    have a := all_marks h.pos h.unmarked.ppp
      (measurableSet_eq_fun (Measurable.tsum z.m) d.moments.meas) z.bare
    have b := all_marks h.pos h.unmarked.ppp
      (measurableSet_lt measurable_const d.moments.meas) d.moments.pos
    filter_upwards [(build h D).moments.pos,a,b] with y hy ha hb
    refine flatten (a:=fun i => Real.exp (y i).2 * d.mass (y i).1)
      (fun i => mul_nonneg (Real.exp_pos _).le (z.nonneg _ _))
      (fun i => mul_pos (Real.exp_pos _) (hb i)) hy (fun i => ?_) rfl
    rw [← show (∑' j, w j (y i).1) = d.mass (y i).1 from ha i,←tsum_mul_left]
    rfl
  mf := fun i => by
    have e := (measurable_pi_apply i.1).comp
      (measurable_fst.snd : Measurable (fun z : (P × Cloud (X × A)) × V => z.1.2))
    exact (z.mf i.2).comp
      (((measurable_fst.fst.prodMk e.fst.fst).prodMk e.fst.snd).prodMk measurable_snd)
  abs := fun i a => z.abs i.2 _
  energy := fun p => (bounded_step (h.mark p) h.pos (d.me.comp measurable_prodMk_left)
      (fun x => z.energy (p,x))).2
  old := z.old_sum h D

end Projection.Cascade
#print axioms Projection.Cascade.Family.positive
#print axioms Projection.Cascade.Valid.old_sum
#print axioms Projection.Cascade.Valid.node
