import Pursuit.ColorRun
import Pursuit.SignGrid
/-! The auxiliary sign model uses the same bare weights as the given
model. Equality in law of conditional draws follows from their atom
probabilities, regardless of how the two sampling maps are chosen. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Clock.Sign.Grid
open Projection.Cascade Projection.Cascade.Color
variable {c : ℝ} {b : ℝ → ℝ} {m : Model c} (h : Grid m b)

def shape : Shape m.B m.J := ⟨m.t,m.d.bare,m.w,m.d.mass,h.depth⟩

variable {h} {u : m.J → ℕ} {s t : ℝ} (p : Paint h.shape s u Unit t)

abbrev aux : Model |t| where
  P := Unit
  A := p.y.A
  B := m.B
  J := m.J
  V := Unit
  ν := Measure.dirac ()
  initial := Measure.dirac ()
  t := m.t
  d := p.y.d
  w := m.w
  f := p.y.f
  grown := p.y.g

def attach (y : Unit × p.y.A) := (p.y.d.forget y.2,p.g y.2)

theorem aligned :
    ∀ᵐ z ∂(aux p).d.bare, MeasurePreserving (id : m.J → m.J) ((aux p).picks z) (m.picks z) := by
  have q : (aux p).d.bare = m.d.bare := p.y.bare
  rw [q]
  have a : ∀ᵐ z ∂(aux p).d.bare, ∀ j, ((aux p).picks z).real {j} = (aux p).prob z j := (aux p).draw.law
  rw [q] at a
  filter_upwards [a,m.draw.law] with z hz he
  refine ⟨measurable_id,?_⟩
  rw [Measure.map_id]
  apply Measure.ext_of_singleton
  intro j
  have v : ((aux p).picks z).real {j} = (m.picks z).real {j} := by
    rw [show ((aux p).picks z).real {j} = _ from hz j,
      show (m.picks z).real {j} = _ from he j]
    change m.w j z / p.y.d.mass z = m.w j z / h.shape.mass z
    rw [p.y.mass]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp v

theorem attachment_law {K : Kernel Unit p.y.A} [IsMarkovKernel K] {r : ℝ}
    (he : ∀ z, MeasurePreserving (fun y => (p.y.d.forget y,p.g y)) (K z)
      (p.y.d.bare.prod (signs r))) :
    MeasurePreserving (attach p) ((aux p).initial ⊗ₘ K) (base h.tree.μ r) := by
  change MeasurePreserving (attach p) (Measure.dirac () ⊗ₘ K) (h.shape.μ.prod (signs r))
  rw [← p.y.bare]
  exact forget_parent (fun z => (p.y.d.forget z,p.g z)) (he ()).measurable (Eventually.of_forall he)

end Projection.Clock.Sign.Grid
#print axioms Projection.Clock.Sign.Grid.aligned
#print axioms Projection.Clock.Sign.Grid.attachment_law
