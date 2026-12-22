import Pursuit.ChildTransport
/-! A single measurable sorting function for every value of the
ancestral parameters. The decoder never depends on the underlying law. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {A : Type} [MeasurableSpace A]

structure Sorter (A : Type) [MeasurableSpace A] where
  run : Cloud A → Cloud A
  meas : Measurable run
  correct : ∀ x, full (tails x) → run x ∈ ranked A ∧
    ∃ u : Equiv.Perm ℕ, ∀ i, run x i = x (u i)

theorem sorter_exists [StandardBorelSpace A] [Nonempty A] :
    Nonempty (Sorter A) := by
  obtain ⟨t,ht,_,g,hg,he⟩ := code (A:=A)
  refine ⟨⟨fun x => g (counts t x),hg.comp (measurable_pi_lambda _ fun i =>
    count_meas (p := id) (fun j => measurable_pi_apply j) (ht i)),?_⟩⟩
  intro x hx
  obtain ⟨e,hr⟩ := sortable hx
  have eq : counts t (fun i => x (e i)) = counts t x := by
    funext i
    exact e.tsum_eq (fun j => (t i).indicator (fun _ => (1:ℝ≥0∞)) (x j))
  have ha : g (counts t x) = fun i => x (e i) := by rw [←eq,he _ hr]
  exact ⟨ha.symm ▸ hr,e,congrFun ha⟩

namespace Sorter
variable (D : Sorter A)

def change (r : ℝ) (f : A → ℝ) (x : Cloud A) :=
  D.run fun i => ((x i).1,(x i).2 + (f (x i).1 - r))

theorem parameterized {P B : Type} [MeasurableSpace P] [MeasurableSpace B]
    {r : P → ℝ} {f : P → A → ℝ} {T : P → B → A}
    (hr : Measurable r) (hf : Measurable (Function.uncurry f))
    (hT : Measurable (Function.uncurry T)) :
    Measurable (fun z : P × Cloud B => D.change (r z.1) (f z.1) (remap (T z.1) z.2)) := by
  apply D.meas.comp
  apply measurable_pi_lambda
  intro i
  have e := (measurable_pi_apply i).comp
    (measurable_snd : Measurable (Prod.snd : P × Cloud B → Cloud B))
  have m := hT.comp (measurable_fst.prodMk e.fst)
  exact m.prodMk (e.snd.add ((hf.comp (measurable_fst.prodMk m)).sub (hr.comp measurable_fst)))

theorem reorders {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {κ : Measure A}
    [IsProbabilityMeasure κ] [IsProbabilityMeasure μ] {s : ℝ} {f : A → ℝ} {p : Ω → Cloud A}
    (hs : s < 1) (h : FiniteStep s κ f)
    (hp : PPP μ (intensity s κ) p) (hr : ∀ᵐ w ∂μ, p w ∈ ranked A) :
    Reorder μ (fun w i => shift s κ f (p w i)) (fun w => D.change (up s κ f) f (p w)) := by
  have mh := hp.mark h.meas
  have e := transfer_full h hp hr (mass_log h.pos hs hp).1
  have g := e.mono fun _ hw => D.correct _ hw
  have m := D.meas.comp (measurable_pi_lambda _ mh.meas)
  exact ⟨fun i => (measurable_pi_apply i).comp m,g.mono (fun _ hh => hh.1),
    g.mono (fun _ hh => hh.2)⟩

end Sorter
end Projection.Cascade
#print axioms Projection.Cascade.sorter_exists
#print axioms Projection.Cascade.Sorter.parameterized
#print axioms Projection.Cascade.Sorter.reorders
