import Pursuit.TreeMass
/-! A finite-depth tree with history type P, marked tree type A and bare
tree type B. All kernels are indexed by the entire common history.
The same construction can be enclosed by another layer. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {P X A B : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] {s t : ℝ}

structure Family (P A B : Type) [MeasurableSpace P] [MeasurableSpace A]
    [MeasurableSpace B] (t : ℝ) where
  cap : t ≤ 1
  original : Kernel P A
  tilted : Kernel P A
  bare : Measure B
  [prior : IsMarkovKernel original]
  [post : IsMarkovKernel tilted]
  [prob : IsProbabilityMeasure bare]
  forget : A → B
  measurable : Measurable forget
  old_law : ∀ p, MeasurePreserving forget (original p) bare
  new_law : ∀ p, MeasurePreserving forget (tilted p) bare
  mass : B → ℝ
  moments : Mass t bare mass
  weighted : P → A → ℝ
  mw : Measurable (Function.uncurry weighted)
  energy : P → ℝ
  me : Measurable energy
  relabel : P → A → A
  mr : Measurable (Function.uncurry relabel)
  transfer : ∀ p, Carries (original p) (tilted p) (relabel p) (weighted p)
    (mass ∘ forget) (fun _ => energy p)

attribute [instance] Family.prior Family.post Family.prob

def leaf (f : P → ℝ) (hf : Measurable f) : Family P Unit Unit 1 where
  cap := le_rfl
  original := Kernel.const _ (Measure.dirac ())
  tilted := Kernel.const _ (Measure.dirac ())
  bare := Measure.dirac ()
  forget := id
  measurable := measurable_id
  old_law := fun _ => MeasurePreserving.id _
  new_law := fun _ => MeasurePreserving.id _
  mass := fun _ => 1
  moments := Mass.unit _
  weighted := fun p _ => Real.exp (f p)
  mw := hf.exp.comp measurable_fst
  energy := f
  me := hf
  relabel := fun _ => id
  mr := measurable_snd
  transfer := fun p => terminal (f:=fun _ => f p) measurable_const

abbrev atParent (K : Kernel (P × X) A) (p : P) :=
  K.comap (Prod.mk p) measurable_prodMk_left

def below (w : P × X → A → ℝ) (p : P) (z : X × A) := w (p,z.1) z.2
def branchSum (w : P × X → A → ℝ) (p : P) (x : Cloud (X × A)) := total x (below w p)
def recursion (s : ℝ) (σ : Kernel P X) (g : P × X → ℝ) (p : P) :=
  up s (σ p) (fun x => g (p,x))

theorem branchSum_meas {w : P × X → A → ℝ} (hw : Measurable (Function.uncurry w)) :
    Measurable (Function.uncurry (branchSum w)) := by
  apply Measurable.tsum
  intro i
  have e := (measurable_pi_apply i).comp
    (measurable_snd : Measurable (Prod.snd : P × Cloud (X × A) → Cloud (X × A)))
  exact e.snd.exp.mul (hw.comp ((measurable_fst.prodMk e.fst.fst).prodMk e.fst.snd))

theorem recursion_meas (s : ℝ) (σ : Kernel P X) [IsMarkovKernel σ]
    {g : P × X → ℝ} (hg : Measurable g) : Measurable (recursion s σ g) := by
  have h : StronglyMeasurable (fun p => ∫ x, Real.exp (s * g (p,x)) ∂σ p) :=
    StronglyMeasurable.integral_kernel_prod_right (κ:=σ)
      (f:=fun p x => Real.exp (s*g (p,x))) (hg.const_mul _).exp.stronglyMeasurable
  exact h.measurable.log.div_const _

structure Level (d : Family (P × X) A B t) (s : ℝ) where
  pos : 0 < s
  lt : s < t
  mark : Kernel P X
  [probMark : IsMarkovKernel mark]
  fin : ∀ p, FiniteStep s (mark p) (fun x => d.energy (p,x))
  first : Kernel P (Cloud (X × A))
  last : Kernel P (Cloud (X × A))
  weights : Measure (Cloud B)
  [probFirst : IsMarkovKernel first]
  [probLast : IsMarkovKernel last]
  [prob : IsProbabilityMeasure weights]
  prior : ∀ p, Process s (mark p ⊗ₘ atParent d.original p) (first p)
  post : ∀ p, Process s (law s (mark p) (fun x => d.energy (p,x)) ⊗ₘ
    atParent d.tilted p) (last p)
  unmarked : Process s d.bare weights

attribute [instance] Level.probMark Level.probFirst Level.probLast Level.prob
end Projection.Cascade
#print axioms Projection.Cascade.leaf
#print axioms Projection.Cascade.branchSum_meas
#print axioms Projection.Cascade.recursion_meas
