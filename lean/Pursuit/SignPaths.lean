import Pursuit.SignDensity
/-! Transfer tests from the uniform seeds to the physical leaf laws. -/
open MeasureTheory Set Filter Real
open scoped unitInterval
noncomputable section
namespace Projection.Clock.Sign
open Projection.Replica Projection.Cascade
variable {c x : ℝ} (a : Tree c) (b : a.B × Coins)

def Tree.draw (v : I) := a.pick (b.1,v)
def Tree.picks := Measure.map (a.draw b) volume

theorem Tree.draw_mp : MeasurePreserving (a.draw b) volume (a.picks b) :=
  ⟨a.pm.comp measurable_prodMk_left,rfl⟩

variable {a} (l : Sign.Level a x) (t : ℝ) (b : a.B × Coins) {n : ℕ}

def Level.mark (j : a.J) := spin (b.2 (l.address j))
def Level.weight (j : a.J) := exp (t * l.mark b j)
def Level.read (i : Fin n) (A : Set (Square n)) (z : Fin n → a.J) :=
  A.indicator 1 (fun ij => a.d (z ij.1) (z ij.2)) * l.mark b (z i)

theorem Level.to_paths (i : Fin n) (A : Set (Square n)) :
    (∫ z, l.obs i A (b,z) * l.reweight n t (b,z) ∂inputs n) =
      ∫ z, l.read b i A z ∂copies (tilt (a.picks b) (l.weight t b)) (Fin n) := by
  rw [l.conditional t b i A]
  have hp : IsProbabilityMeasure (tilt volume (l.W t b)) :=
    tilt_prob (exp_pos _) (l.W_meas _ _) (l.W_bound _ _)
  have e := tilt_map (a.draw_mp b) (measurable_of_countable (l.weight t b))
    (L:=l.W t b) (fun _ => rfl)
  exact transport (copy_push e n) (measurable_of_countable (l.read b i A))

theorem Level.from_paths (i : Fin n) (A : Set (Square n)) :
    (∫ z, l.obs i A (b,z) ∂inputs n) =
      ∫ z, l.read b i A z ∂copies (a.picks b) (Fin n) :=
  transport (copy_push (a.draw_mp b) n) (measurable_of_countable (l.read b i A))

variable {l} {b} {b' : a.B × Coins} {t : ℝ}
theorem compare {X : Type} [MeasurableSpace X] {ρ : Measure X} [IsProbabilityMeasure ρ]
    {u v : X → a.J} (e : MeasurePreserving u ρ (tilt (a.picks b) (l.weight t b)))
    (f : MeasurePreserving v ρ (a.picks b')) (depth : ∀ i j, a.d (u i) (u j) = a.d (v i) (v j))
    (sg : ∀ i, l.mark b (u i) = l.mark b' (v i)) (i : Fin n) (A : Set (Square n)) :
    (∫ z, l.obs i A (b,z) * l.reweight n t (b,z) ∂inputs n) =
      ∫ z, l.obs i A (b',z) ∂inputs n := by
  rw [l.to_paths t b i A,l.from_paths b' i A,
    ←transport (copy_push e n) (measurable_of_countable (l.read b i A)),
    ←transport (copy_push f n) (measurable_of_countable (l.read b' i A))]
  apply integral_congr_ae
  filter_upwards with z
  simp only [Level.read,depth,sg]

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Level.to_paths
#print axioms Projection.Clock.Sign.Level.from_paths
#print axioms Projection.Clock.Sign.compare
