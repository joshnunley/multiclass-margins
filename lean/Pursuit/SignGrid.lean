import Pursuit.SignLayout
import Pursuit.ClockDelete
/-! Both depth laws on the actual cascade use the draw supplied by
Model, with no independent realizations of the old tree per replica. -/
open MeasureTheory Set Filter
open scoped unitInterval Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock.Sign
open Projection.Observation Projection.Ordered Projection.Replica Projection.Cascade
variable {c : ℝ} {b : ℝ → ℝ} {m : Model c}

structure Grid (m : Model c) (b : ℝ → ℝ) where
  mono : Monotone b
  depth : m.J → m.J → ℕ
  legal : Agrees m.ν m.d m.w m.f depth m.f
  code : ℕ → ℝ
  diag : ∀ i, code (depth i i) = b 1
  symm : ∀ i j, code (depth i j) = code (depth j i)
  ultr : ∀ i j k, min (code (depth i j)) (code (depth i k)) ≤ code (depth j k)

def Grid.tree (g : Grid m b) : Tree (b 1) where
  B := m.B
  J := m.J
  μ := m.d.bare
  pick := Function.uncurry m.draw.pick
  pm := m.draw.meas
  d i j := g.code (g.depth i j)
  diag := g.diag
  symm := g.symm
  ultr := g.ultr

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    (o : Old ι) (u : UniformGG) (p : Block ι)
    {α : Type} [Fintype α] {n : ℕ} (g : Grid m b)

def Grid.marked := g.tree.marked (uniform.map b)
def Grid.read (e : Layout α n) : m.system.Past α → Panel ι n := fetch g.tree o p e

omit [Fintype α] in
theorem Grid.read_meas (e : Layout α n) : Measurable (g.read o p e) :=
  fetch_meas g.tree o p e

theorem Grid.depth_law (h : g.marked) (e : Layout α n) :
    (m.system.past α).map (g.read o p e) = u.σ.map (o.round u p n b) :=
  (fetch_law g.tree o p e).trans (Tree.round h g.mono u _ o p)

def Grid.edge (e : Model.Depths 2) := o.result.q (g.code (e 0 1))

include u in
theorem Grid.pair_law (h : g.marked) :
    (m.d.bare.prod (inputs 2)).map (g.edge o ∘ rankOf m g.depth) =
      uniform.map (o.result.q ∘ b) := by
  have q := o.result.path.meas.measurable
  have e := Tree.two h g.mono u
  have f : Measurable (fun z : g.tree.B × (Fin 2 → I) => g.tree.matrix z (0,1)) :=
    (measurable_pi_apply _).comp g.tree.meas
  exact (Measure.map_map q f).symm.trans
    ((congrArg (Measure.map o.result.q) e).trans (Measure.map_map q g.mono.measurable))

structure Sequence (m : ℕ → Model c) where
  grid : ℕ → ℝ → ℝ
  shrinking : Refine grid
  step : ∀ n, Grid (m n) (grid n)
  marked : ∀ n, (step n).marked

variable {M : ℕ → Model c}
def Sequence.bare (d : Sequence M) (v : UniformGG) : Bare o M where
  depth n := (d.step n).depth
  legal n := (d.step n).legal
  grid n := (d.step n).edge o
  b := d.grid
  refine := d.shrinking
  law n := (d.step n).pair_law o v (d.marked n)

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Grid.depth_law
#print axioms Projection.Clock.Sign.Grid.pair_law
#print axioms Projection.Clock.Sign.Sequence.bare
