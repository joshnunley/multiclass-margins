import Pursuit.DepthComparison
/-! Restore either one or two rows. Synchronized limits may initially
be different. Which bare array is used for the insertion is explicit. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Replica
open Projection.Cascade Projection.Cascade.Model Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] {c : ℝ}
  {a : ℕ → System (Real.exp (-c)) (Real.exp c)} {m : ℕ → Model c}
  {q r : ℝ → Mat ι}

abbrev Sensor (ι : Type) [Fintype ι] [DecidableEq ι] := Mat ι →L[ℝ] ℝ

def moment (q : ℝ → Mat ι) (L : Sensor ι) (f : ℝ →ᵇ ℝ) :=
  ∫ s, f (probe L (q s)) ∂uniform

structure Deletion (a : ℕ → System (Real.exp (-c)) (Real.exp c))
    (m : ℕ → Model c) (q r : ℝ → Mat ι) where
  depth : ∀ n, (m n).J → (m n).J → ℕ
  legal : ∀ n, Agrees (m n).ν (m n).d (m n).w (m n).f (depth n) (m n).f
  grid : ℕ → Depths 2 → Mat ι
  overlap : ∀ n, (a n).Worlds → (Fin 2 → (a n).Seed) → Mat ι
  meas : ∀ n, StronglyMeasurable (Function.uncurry (overlap n))
  comparison : ∀ (L : Sensor ι) (f : ℝ →ᵇ ℝ) j,
    Comparison (a:=a) (b:=fun n => (m n).system)
      (fun n z x => f (probe L (overlap n z x)))
      (fun n => (m n).depthTest (depth n) (fun e => f (probe L (grid n e)))) j
  deleted : ∀ (L : Sensor ι) (f : ℝ →ᵇ ℝ),
    Tendsto (fun n => (m n).bareMean (depth n) (fun e => f (probe L (grid n e))))
      atTop (𝓝 (moment q L f))
  restored : ∀ (L : Sensor ι) (f : ℝ →ᵇ ℝ),
    Tendsto (fun n => Gibbs (a n) (m:=2) (fun z x => f (probe L (overlap n z x))))
      atTop (𝓝 (moment r L f))

theorem Deletion.identify (d : Deletion a m q r)
    (hq : Path q) (mq : MonotoneOn q (Ico 0 1)) (rq : Right q)
    (hr : Path r) (mr : MonotoneOn r (Ico 0 1)) (rr : Right r) :
    EqOn q r (Ico 0 1) := by
  apply identify_paths hq mq rq hr mr rr
  intro L f
  have hp : Continuous (probe L) :=
    (continuous_const.mul (Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional).add L.continuous
  have hb (x) : ‖f x‖ ≤ ‖f‖ + 1 := (f.norm_coe_le_norm x).trans (by simp)
  have ha (n) : (a n).Control (m:=2) (fun z x => f (probe L (d.overlap n z x))) (‖f‖+1) :=
    System.bounded ((f.continuous.comp hp).comp_stronglyMeasurable (d.meas n)).measurable
      (fun _ _ => hb _)
  have e := compare_depth (m:=m) (a:=a) (ℓ:=d.depth)
    (G:=fun n x => f (probe L (d.grid n x))) (F:=fun n z x => f (probe L (d.overlap n z x)))
    (by positivity : 0 < ‖f‖+1) ha (fun _ _ => hb _) d.legal (d.comparison L f) (d.deleted L f)
  exact tendsto_nhds_unique e (d.restored L f)

end Projection.Replica
#print axioms Projection.Replica.Deletion.identify
