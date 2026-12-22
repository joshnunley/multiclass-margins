import Pursuit.LeafDensity
/-! Apply a law-preserving transformation to the marks in a log-weight
window. The ordered Poisson law is unchanged. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade.Rank
variable {A : Type} [MeasurableSpace A] {κ : Measure A} [IsProbabilityMeasure κ]
  {s : ℝ} {f : A → A} {S : Set ℝ} {μ : Measure (Cloud A)}

open scoped Classical in
def adjust (f : A → A) (S : Set ℝ) (x : ℝ) (a : A) := if x ∈ S then f a else a
def window (f : A → A) (S : Set ℝ) (z : A × ℝ) := (adjust f S z.2 z.1,z.2)
def shiftAll (f : A → A) (S : Set ℝ) (z : Cloud A) (i : ℕ) := window f S (z i)

theorem window_mp (hf : MeasurePreserving f κ κ) (hS : MeasurableSet S) :
    MeasurePreserving (window f S) (intensity s κ) (intensity s κ) := by
  have m : Measurable (Function.uncurry (adjust f S)) :=
    Measurable.ite (measurable_fst hS) (hf.measurable.comp measurable_snd) measurable_snd
  have g : ∀ x, (κ.map (adjust f S x)) = κ := by
    intro x
    by_cases hx : x ∈ S
    · simpa [show adjust f S x = f from by ext a; simp [adjust,hx]] using hf.map_eq
    rw [show adjust f S x = id from by ext a; simp [adjust,hx],Measure.map_id]
  have q := (MeasurePreserving.id (volume : Measure ℝ)).skew_product m (Eventually.of_forall g)
  have r : MeasurePreserving (window f S) (κ.prod volume) (κ.prod volume) :=
    Measure.measurePreserving_swap.comp (q.comp Measure.measurePreserving_swap)
  exact density_push (f:=fun z : A × ℝ => rate s z.2) r ((rate_meas s).comp measurable_snd)

variable [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure μ]
theorem shift_mp (hs : 0 < s) (hp : Process s κ μ) (hf : MeasurePreserving f κ κ)
    (hS : MeasurableSet S) : MeasurePreserving (shiftAll f S) μ μ := by
  have r := window_mp (s:=s) hf hS
  have h : PPP μ (intensity s κ) (shiftAll f S) := hp.ppp.move r
  have a : ∀ᵐ z ∂μ, shiftAll f S z ∈ ranked A := hp.sorted
  refine ⟨measurable_pi_lambda _ h.meas,?_⟩
  exact (h.ranked_law hp.ppp (fun t => finite_tail hs t) a hp.sorted).trans Measure.map_id

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.window_mp
#print axioms Projection.Cascade.Rank.shift_mp
