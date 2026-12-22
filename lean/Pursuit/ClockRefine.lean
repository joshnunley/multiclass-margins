import Pursuit.ClockSync
import Mathlib.Topology.Order.Monotone
/-! Approximate the matrix and ancestry simultaneously on refining
grids. The projection data can jump, but the uniform clock has no atoms. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    {ν : Measure (Block ι)} {Ψ : Type} [MeasurableSpace Ψ] {σ : Measure Ψ} {V : Ψ → Table}

structure Refine (b : ℕ → ℝ → ℝ) : Prop where
  meas : ∀ n, Measurable (b n)
  shrink : ∀ t ∈ Ico (0:ℝ) 1, Tendsto (fun n => b n t) atTop (𝓝 t)

theorem continuity {f : ℝ → ℝ} (h : Monotone f) :
    ∀ᵐ t ∂uniform, ContinuousAt f t := by
  apply ae_restrict_of_ae
  rw [ae_iff]
  exact h.countable_not_continuousAt.measure_zero _

namespace Coupled
variable (d : Coupled ν) {b : ℕ → ℝ → ℝ}

theorem dist_le (x y : ℝ) : dist (d.q x) (d.q y) ≤ dist (d.q x).trace (d.q y).trace := by
  wlog h : y ≤ x generalizing x y
  · rw [dist_comm,dist_comm (d.q x).trace]
    exact this y x (le_of_not_ge h)
  rw [dist_eq_norm_sub,Real.dist_eq,← trace_sub]
  exact (Pressure.norm_trace (sub_nonneg.mpr (d.mono h))).trans (le_abs_self _)

theorem convergence (r : Refine b) :
    ∀ᵐ t ∂uniform, Tendsto (fun n => d.pathAt (b n t)) atTop (𝓝 (d.pathAt t)) := by
  have a : Monotone (fun s => (d.q s).trace) := fun _ _ he => trace_inc (d.mono he)
  filter_upwards [inside,continuity a,continuity d.ordered] with t ht hh hk
  have e := r.shrink t ht
  have c := hh.tendsto.comp e
  have q : Tendsto (fun n => d.q (b n t)) atTop (𝓝 (d.q t)) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    exact (Metric.tendsto_nhds.mp c ε he).mono fun i h => (d.dist_le _ _).trans_lt h
  exact q.prodMk_nhds (hk.tendsto.comp e)

theorem finite (r : Refine b)
    (k : ∀ i j : ℕ, i ≠ j → MeasurePreserving (fun w => V w i j) σ uniform)
    (p : Block ι) (m : ℕ) :
    ∀ᵐ w ∂σ, Tendsto (fun n => mask (fun w i j => d.pathAt (b n (V w i j))) p m w)
      atTop (𝓝 (mask (fun w i j => d.pathAt (V w i j)) p m w)) := by
  have a : ∀ᵐ w ∂σ, ∀ i j : ℕ, i ≠ j →
      Tendsto (fun n => d.pathAt (b n (V w i j))) atTop (𝓝 (d.pathAt (V w i j))) := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases e : i = j
    · simp [e]
    exact ((k i j e).quasiMeasurePreserving.ae (d.convergence r)).mono fun _ t _ => t
  filter_upwards [a] with w hw
  apply tendsto_pi_nhds.mpr
  intro z
  by_cases h : z.1 = z.2
  · simp [mask,h]
  simpa [mask,h] using hw _ _ (show z.1.val ≠ z.2.val from fun e => h (Fin.ext e))

end Coupled
end Projection.Clock
#print axioms Projection.Clock.Coupled.dist_le
#print axioms Projection.Clock.Coupled.convergence
#print axioms Projection.Clock.Coupled.finite
