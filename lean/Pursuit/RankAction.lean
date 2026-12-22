import Pursuit.RankSingle
/-! Coordinatewise mark symmetries can be chosen separately by rank. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade.Rank
variable {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    {κ : Measure A} [IsProbabilityMeasure κ] {μ : Measure (Cloud A)}
    [IsProbabilityMeasure μ] {s : ℝ} (hs : 0 < s) (hp : Process s κ μ)
    {f : ℕ → A → A} (hf : ∀ i, MeasurePreserving (f i) κ κ)

def partialShift (f : ℕ → A → A) (u : Finset ℕ) (z : Cloud A) (i : ℕ) :=
  (if i ∈ u then f i (z i).1 else (z i).1,(z i).2)
def action (f : ℕ → A → A) (z : Cloud A) (i : ℕ) := (f i (z i).1,(z i).2)

include hs hp hf
theorem finite_mp (u : Finset ℕ) : MeasurePreserving (partialShift f u) μ μ := by
  induction u using Finset.induction_on with
  | empty =>
    rw [show partialShift f ∅ = id from by funext z i; simp [partialShift]]
    exact MeasurePreserving.id _
  | @insert i u hi ih =>
    have e : partialShift f (insert i u) = single (f i) i ∘ partialShift f u := by
      funext z j
      by_cases h : j = i <;> simp [partialShift,single,h,hi]
    rw [e]
    exact (single_mp hs hp (hf i) i).comp ih

theorem action_mp : MeasurePreserving (action f) μ μ := by
  have m : Measurable (action f) := measurable_pi_lambda _ fun i =>
    ((hf i).measurable.comp (measurable_pi_apply i).fst).prodMk (measurable_pi_apply i).snd
  refine ⟨m,?_⟩
  let D (u : Finset ℕ) := μ.map (u.restrict (π:=fun _ => A × ℝ))
  have hm : IsProjectiveLimit (α:=fun _ : ℕ => A × ℝ) μ D := fun _ => rfl
  have hq : IsProjectiveLimit (α:=fun _ : ℕ => A × ℝ) (μ.map (action f)) D := by
    intro u
    have k := finite_mp hs hp hf u
    have e : u.restrict (π:=fun _ => A × ℝ) ∘ action f = u.restrict ∘ partialShift f u := by
      funext z j
      exact Prod.ext (if_pos j.property).symm rfl
    rw [Measure.map_map u.measurable_restrict m,e,← Measure.map_map u.measurable_restrict
      k.measurable,k.map_eq]
  exact (hm.unique hq).symm

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.finite_mp
#print axioms Projection.Cascade.Rank.action_mp
