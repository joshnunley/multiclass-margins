import Pursuit.OneSorter
/-! A recursion step for a marked tree with countably many children.
A and B can be entire marked subtrees, including every child weight. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {A B : Type} [MeasurableSpace A] [MeasurableSpace B]
  {κ : Measure A} {ν : Measure B} {s : ℝ} {T : A → B} {w : A → ℝ} {v f : B → ℝ}
  {μ : Measure (Cloud A)} {η : Measure (Cloud B)}

structure Process (s : ℝ) (κ : Measure A) (μ : Measure (Cloud A)) : Prop where
  ppp : PPP μ (intensity s κ) id
  sorted : ∀ᵐ x ∂μ, x ∈ ranked A

/-- T relabels all descendants. The scalar f depends on the retained data.
In a leaf application v is one and w is the positive multiplying function. -/
structure Carries (κ : Measure A) (ν : Measure B) (T : A → B)
    (w : A → ℝ) (v f : B → ℝ) : Prop where
  transport : MeasurePreserving T κ ν
  old : Measurable w
  new : Measurable v
  energy : Measurable f
  relation : ∀ᵐ x ∂κ, w x = Real.exp (f (T x)) * v (T x)

theorem terminal {f : A → ℝ} (hf : Measurable f) :
    Carries κ κ id (fun x => Real.exp (f x)) (fun _ => 1) f :=
  ⟨MeasurePreserving.id _,hf.exp,measurable_const,hf,Eventually.of_forall fun _ => by simp⟩

def update (D : Sorter B) (T : A → B) (f : B → ℝ) (r : ℝ) (x : Cloud A) :=
  D.change r f (remap T x)

theorem Carries.lift [IsProbabilityMeasure κ] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ] [StandardBorelSpace B] [Nonempty B]
    (d : Carries κ ν T w v f) (D : Sorter B)
    (hs : s < 1) (h : FiniteStep s ν f) (hp : Process s κ μ)
    (hq : Process s (law s ν f) η) :
    Carries μ η (update D T f (up s ν f)) (fun x => total x w) (fun y => total y v)
      (fun _ => up s ν f) ∧
    Reorder μ (fun x i => shift s ν f (remap T x i)) (update D T f (up s ν f)) := by
  have hremap : PPP μ (intensity s ν) (remap T) := hp.ppp.move (push_law d.transport s)
  have hr : ∀ᵐ x ∂μ, remap T x ∈ ranked B := hp.sorted
  have e := D.reorders hs h hremap hr
  refine ⟨⟨⟨measurable_pi_lambda _ e.meas,?_⟩,total_meas d.old,total_meas d.new,
    measurable_const,?_⟩,e⟩
  · have eq := branch_law h hremap e hq.ppp hq.sorted
    rw [Measure.map_id] at eq
    exact eq
  · have ha := all_marks h.pos hp.ppp (measurableSet_eq_fun d.old
      ((d.energy.comp d.transport.measurable).exp.mul (d.new.comp d.transport.measurable))) d.relation
    filter_upwards [ha,e.perm] with x hx he
    obtain ⟨π,hπ⟩ := he
    exact telescope (T:=T) (x:=x) (y:=update D T f (up s ν f) x) (f:=f) hx π hπ

end Projection.Cascade
#print axioms Projection.Cascade.terminal
#print axioms Projection.Cascade.Carries.lift
