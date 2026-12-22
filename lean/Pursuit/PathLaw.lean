import Pursuit.PathMix
/-! Track two nonnegative terminal observables simultaneously. Their
two expectations at a fixed history can already include separate
terminal draws. Shared nodes are integrated only once. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade.Path
variable {P X A B J : Type} [MeasurableSpace P] [MeasurableSpace X]
  [MeasurableSpace A] [MeasurableSpace B] {s t : ℝ}
abbrev Values := ℝ≥0∞ × ℝ≥0∞
abbrev Labels (J : Type) := J → Values
abbrev One (P : Type) := P → Values
abbrev Pair (P : Type) := P → ℕ → ℝ≥0∞

def advance (σ : P → Measure X) (y : One (P × X)) : One P := fun p =>
  (∫⁻ x, (y (p,x)).1 ∂σ p,∫⁻ x, (y (p,x)).2 ∂σ p)

def couple (σ : P → Measure X) (y : One (P × X)) (q : Pair (P × X)) : Pair P :=
  fun p n => match n with
    | 0 => (advance σ y p).1 * (advance σ y p).2
    | k+1 => ∫⁻ x, q (p,x) k ∂σ p

def tree (d : Family P A B t) (u : Bool) := if u then d.tilted else d.original
instance prob_tree (d : Family P A B t) (u : Bool) : IsMarkovKernel (tree d u) := by
  unfold tree; split <;> infer_instance

structure Law (d : Family P A B t) (u : Bool) (ℓ : J → J → ℕ)
    (H : P × A → Labels J) (y : One P) (q : Pair P) : Prop where
  meas : Measurable H
  separate : ∀ p, MeasurePreserving (fun a => (d.forget a,H (p,a))) (tree d u p)
    (d.bare.prod ((tree d u p).map (fun a => H (p,a))))
  fst : ∀ p i, (∫⁻ a, (H (p,a) i).1 ∂tree d u p) = (y p).1
  snd : ∀ p i, (∫⁻ a, (H (p,a) i).2 ∂tree d u p) = (y p).2
  split : ∀ p i j, (∫⁻ a, (H (p,a) i).1 * (H (p,a) j).2 ∂tree d u p) = q p (ℓ i j)

def extend (H : (P × X) × A → Labels J) (z : P × Cloud (X × A)) : Labels (ℕ × J) :=
  fun i => H (descend z i.1) i.2

theorem extend_meas {H : (P × X) × A → Labels J} (m : Measurable H) :
    Measurable (extend H) :=
  measurable_pi_lambda _ fun i => (measurable_pi_apply i.2).comp (m.comp (descend_meas i.1))

variable {d : Family (P × X) A B t} (h : Level d s) (u : Bool)

def transition (p : P) := if u then law s (h.mark p) (fun x => d.energy (p,x)) else h.mark p
instance prob_transition (p : P) : IsProbabilityMeasure (transition h u p) := by
  unfold transition; split
  · exact (h.fin p).probability
  infer_instance

variable [StandardBorelSpace A] [StandardBorelSpace B] [StandardBorelSpace X]
  [Nonempty A] [Nonempty B] [Nonempty X]

theorem process (D : Sorter (X × A)) (p : P) :
    Process s (transition h u p ⊗ₘ atParent (tree d u) p) (tree (build h D) u p) := by
  cases u
  · exact h.prior p
  · exact h.post p

end Projection.Cascade.Path
#print axioms Projection.Cascade.Path.extend_meas
#print axioms Projection.Cascade.Path.process
