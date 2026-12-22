import Pursuit.Ancestor
/-! One entire level of a variable-depth finite recursion. Use terminal
at the last mark and parent each time a new level is prepended. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
  {σ : Measure X} [IsProbabilityMeasure σ]
  {κ : Kernel X A} {ν : Kernel X B} [IsMarkovKernel κ] [IsMarkovKernel ν]
  {s : ℝ} {f : X → ℝ} {T : X → A → B} {w : X × A → ℝ} {v : X × B → ℝ}

theorem parent [StandardBorelSpace X] [StandardBorelSpace B] [Nonempty X] [Nonempty B]
    {μ : Measure (Cloud (X × A))} [IsProbabilityMeasure μ] {η : Measure (Cloud (X × B))}
    (hs : s < 1) (h : FiniteStep s σ f) (D : Sorter (X × B))
    (hp : Process s (σ ⊗ₘ κ) μ) (hq : Process s (law s σ f ⊗ₘ ν) η)
    (ht : Measurable (Function.uncurry T)) (hw : Measurable w) (hv : Measurable v)
    (hc : ∀ᵐ x ∂σ, Carries (κ x) (ν x) (T x) (fun y => w (x,y))
       (fun y => v (x,y)) (fun _ => f x)) :
    Carries μ η (update D (fiber T) (fun z => f z.1) (up s σ f))
      (fun x => total x w) (fun y => total y v) (fun _ => up s σ f) ∧
    Reorder μ (fun x i => (((x i).1.1,T (x i).1.1 (x i).1.2), (x i).2 + delta s σ f (x i).1.1))
      (update D (fiber T) (fun z => f z.1) (up s σ f)) := by
  have d := bind_child ht hw hv h.meas hc
  obtain ⟨hf,he⟩ := finite_fiber h ν
  rw [←tilt_fiber h ν] at hq
  have out := d.lift D hs hf hp hq
  unfold shift delta at out
  rw [he] at out
  exact out

/-! The law of the entire tree of weights after forgetting marks. -/

theorem tree_projection {α : Measure A} {β : Measure B} [IsProbabilityMeasure β]
    {μ : Measure (Cloud A)} [IsProbabilityMeasure μ] {η : Measure (Cloud B)}
    [StandardBorelSpace B] [Nonempty B] {T : A → B} (hs : 0 < s)
    (hp : Process s α μ) (hq : Process s β η) (ht : MeasurePreserving T α β) :
    MeasurePreserving (remap T) μ η := by
  have h : PPP μ (intensity s β) (remap T) :=
    hp.ppp.move (push_law ht s)
  have e := h.ranked_law hq.ppp (fun _ => finite_tail hs _) hp.sorted hq.sorted
  rw [Measure.map_id] at e
  exact ⟨measurable_pi_lambda _ h.meas,e⟩

theorem forget_parent {β : Measure B} [IsProbabilityMeasure β]
    (T : A → B) (ht : Measurable T) (he : ∀ᵐ x ∂σ, MeasurePreserving T (κ x) β) :
    MeasurePreserving (fun z : X × A => T z.2) (σ ⊗ₘ κ) β := by
  have h := map_fiber (ν := Kernel.const X β) (T:=fun _ => T)
    (ht.comp measurable_snd) he
  rw [Measure.compProd_const] at h
  have hs : MeasurePreserving Prod.snd (σ.prod β) β :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  exact hs.comp h

end Projection.Cascade
#print axioms Projection.Cascade.parent
#print axioms Projection.Cascade.tree_projection
#print axioms Projection.Cascade.forget_parent
