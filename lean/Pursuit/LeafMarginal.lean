import Pursuit.LeafAnnealed
/-! Marginalizing a replica's terminal tilt leaves exactly the
conditional old-weight draw on the transformed bare tree. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade.Model
open Projection.Replica
variable {c : ℝ} (m : Model c)

theorem terminal_one (y : m.P × m.A) (i : m.J) :
    (∫⁻ v, ENNReal.ofReal (m.post y (i,v)) ∂m.ν) = 1 := by
  have h := (bounded_step m.ν zero_lt_one
    ((m.grown.valid.mf i).comp (measurable_prodMk_left (x:=y)))
    (fun v => m.grown.valid.abs i (y,v))).1.fin
  simp only [Function.comp_apply,one_mul] at h
  have e := m.leaf_pos y i
  unfold post
  rw [← ofReal_integral_eq_lintegral_ofReal (h.div_const (leafValue m.ν m.f i y))
    (Eventually.of_forall fun v => div_nonneg (Real.exp_pos _).le e.le),integral_div]
  change ENNReal.ofReal (leafValue m.ν m.f i y / leafValue m.ν m.f i y) = 1
  rw [div_self e.ne',ENNReal.ofReal_one]

def picks (b : m.B) := Measure.map (m.draw.pick b) volume

theorem pick_meas (b : m.B) : Measurable (m.draw.pick b) :=
  m.draw.meas.comp measurable_prodMk_left

instance pick_prob (b : m.B) : IsProbabilityMeasure (m.picks b) :=
  Measure.isProbabilityMeasure_map (m.pick_meas b).aemeasurable

theorem marginal {y : m.P × m.A}
    (hd : ∀ i, (m.picks (m.d.forget y.2)).real {i} = m.prob (m.d.forget y.2) i) :
    MeasurePreserving Prod.fst (m.after y) (m.picks (m.d.forget y.2)) := by
  let b := m.d.forget y.2
  have e : baseCount m.ν (m.prob b) = (m.picks b).prod m.ν := by
    have h := count_prod_push (m.pick_meas b) hd (Equiv.refl _) m.ν
    have q : MeasurePreserving (m.draw.pick b) volume (m.picks b) := ⟨m.pick_meas b,rfl⟩
    exact h.map_eq.symm.trans (q.prod (MeasurePreserving.id m.ν)).map_eq
  refine ⟨measurable_fst,?_⟩
  ext s hs
  let F (z : m.J × m.V) := ENNReal.ofReal (m.post y z)
  have hm : Measurable F := (m.post_meas y).ennreal_ofReal
  have a (i) : (∫⁻ v, (Prod.fst ⁻¹' s).indicator F (i,v) ∂m.ν) =
      s.indicator (fun _ => (1:ℝ≥0∞)) i := by
    by_cases hi : i ∈ s
    · simpa [Set.indicator,hi,F] using m.terminal_one y i
    · simp [Set.indicator,hi]
  change (Measure.map Prod.fst ((baseCount m.ν (m.prob b)).withDensity F)) s = _
  rw [Measure.map_apply measurable_fst hs,e,withDensity_apply _ (measurable_fst hs),
    ←lintegral_indicator (measurable_fst hs),lintegral_prod _ (hm.indicator (measurable_fst hs)).aemeasurable]
  simp_rw [a]
  exact lintegral_indicator_one hs

end Projection.Cascade.Model
#print axioms Projection.Cascade.Model.terminal_one
#print axioms Projection.Cascade.Model.marginal
