import Pursuit.ClockArray
import Pursuit.Deletion
/-! Identify the limit of the unweighted two-leaf readout directly
from the rounded law of one edge. -/
open MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction unitInterval
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered Projection.Replica
open Projection.Cascade Projection.Cascade.Model
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)]
    {o : Old ι} {c : ℝ} {m : ℕ → Model c}

def rankOf (d : Model c) (l : d.J → d.J → ℕ) (z : d.B × (Fin 2 → I)) :=
  d.array l (fun i => d.draw.pick z.1 (z.2 i))

structure Bare (o : Old ι) (m : ℕ → Model c) where
  depth : ∀ n, (m n).J → (m n).J → ℕ
  legal : ∀ n, Agrees (m n).ν (m n).d (m n).w (m n).f (depth n) (m n).f
  grid : ℕ → Depths 2 → Mat ι
  b : ℕ → ℝ → ℝ
  refine : Refine b
  law : ∀ n, ((m n).d.bare.prod (copies (volume : Measure I) (Fin 2))).map
    (grid n ∘ rankOf (m n) (depth n)) = uniform.map (o.result.q ∘ b n)

omit [Fintype ι] [DecidableEq ι] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem integral_bare (d : Model c) (l : d.J → d.J → ℕ) (G : Depths 2 → Mat ι)
    (M : ℝ → Mat ι) (r : Mat ι → ℝ) (hr : Measurable r) (hm : Measurable M)
    (C : ℝ) (hc : ∀ x, ‖r x‖ ≤ C)
    (e : (d.d.bare.prod (copies (volume : Measure I) (Fin 2))).map (G ∘ rankOf d l) =
      uniform.map M) : d.bareMean l (r ∘ G) = ∫ x, r (M x) ∂uniform := by
  have g : Measurable (G ∘ rankOf d l) :=
    (measurable_of_countable (fun x => G (d.array l x))).comp
      (measurable_pi_lambda _ fun i => d.draw.meas.comp
        (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)))
  have hi : Integrable (r ∘ G ∘ rankOf d l) (d.d.bare.prod (copies (volume : Measure I) (Fin 2))) :=
    Integrable.of_bound (hr.comp g).aestronglyMeasurable C (Eventually.of_forall fun _ => hc _)
  rw [← integral_map (μ:=uniform) hm.aemeasurable hr.aestronglyMeasurable,
    ← e,integral_map g.aemeasurable hr.aestronglyMeasurable]
  exact (integral_prod _ hi).symm

theorem bounded_limit {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    (y : ℕ → ℝ → X) (z : ℝ → X) (hy : ∀ n, Measurable (y n))
    (ht : ∀ᵐ x ∂uniform, Tendsto (fun n => y n x) atTop (𝓝 (z x)))
    (g : X → ℝ) (hg : Continuous g) (C : ℝ) (hc : ∀ x, ‖g x‖ ≤ C) :
    Tendsto (fun n => ∫ x, g (y n x) ∂uniform) atTop (𝓝 (∫ x, g (z x) ∂uniform)) := by
  refine tendsto_integral_of_dominated_convergence (fun _ => C) ?_ (integrable_const _) ?_ ?_
  · exact fun n => (hg.measurable.comp (hy n)).aestronglyMeasurable
  · exact fun _ => Eventually.of_forall fun _ => hc _
  exact ht.mono fun x h => (hg.tendsto _).comp h

omit [SecondCountableTopology (Mat ι)] in
theorem Coupled.approx {ν : Measure (Block ι)} (d : Coupled ν)
    {b : ℕ → ℝ → ℝ} (r : Refine b) (L : Sensor ι) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => ∫ x, f (probe L (d.q (b n x))) ∂uniform)
      atTop (𝓝 (moment d.q L f)) := by
  have hp : Continuous (probe L) :=
    (continuous_const.mul (Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional).add L.continuous
  have hm := f.continuous.comp hp
  have p : Continuous (fun z : Block ι => f (probe L z.1)) := hm.comp continuous_fst
  exact bounded_limit (fun n x => d.pathAt (b n x)) d.pathAt
    (fun n => d.law.measurable.comp (r.meas n)) (d.convergence r)
    (fun z => f (probe L z.1)) p ‖f‖ (fun _ => f.norm_coe_le_norm _)

theorem Bare.limit (h : Bare o m) (L : Sensor ι) (f : ℝ →ᵇ ℝ) :
    Tendsto (fun n => (m n).bareMean (h.depth n) (fun e => f (probe L (h.grid n e))))
      atTop (𝓝 (moment o.result.q L f)) := by
  have hp : Continuous (probe L) :=
    (continuous_const.mul (Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional).add L.continuous
  have hm := f.continuous.comp hp
  have k (n) : Measurable (o.result.q ∘ h.b n) := o.result.path.meas.measurable.comp (h.refine.meas n)
  have eq (n) : (m n).bareMean (h.depth n) (fun e => f (probe L (h.grid n e))) =
      ∫ x, f (probe L (o.result.q (h.b n x))) ∂uniform :=
    integral_bare (m n) (h.depth n) (h.grid n) _ (f ∘ probe L) hm.measurable
      (k n) ‖f‖ (fun _ => f.norm_coe_le_norm _) (h.law n)
  exact (o.result.approx h.refine L f).congr' (Eventually.of_forall fun n => (eq n).symm)

end Projection.Clock
#print axioms Projection.Clock.Coupled.approx
#print axioms Projection.Clock.Bare.limit
