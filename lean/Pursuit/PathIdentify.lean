import Pursuit.PathQuantile
/-! A trace correction turns arbitrary real matrix entries into
monotone scalar probes. Subtracting opposite probes recovers the entry. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Ordered
open Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {a b : ℝ → Mat ι} (L : Mat ι →L[ℝ] ℝ)

def probe (x : Mat ι) := ‖L‖ * x.trace + L x

theorem probe_mono : Monotone (probe L) := by
  intro x y h
  have e := (L.le_opNorm (y-x)).trans (mul_le_mul_of_nonneg_left
    (Pressure.norm_trace (sub_nonneg.mpr h)) (norm_nonneg _))
  rw [map_sub,trace_sub,Real.norm_eq_abs] at e
  unfold probe
  linarith [(abs_le.mp e).1]

theorem probe_score (ha : Path a) (hm : MonotoneOn a (Ico 0 1)) (hr : Right a) :
    Score (probe L ∘ a) := by
  have h : Continuous (probe L) :=
    (continuous_const.mul (Matrix.traceLinearMap ι ℝ ℝ).continuous_of_finiteDimensional).add L.continuous
  exact ⟨(h.comp_stronglyMeasurable ha.meas).measurable,
    fun _ hx _ hy he => probe_mono L (hm hx hy he),
    fun s hs => (h.tendsto _).comp (hr s hs).tendsto⟩

theorem identify_paths (ha : Path a) (hma : MonotoneOn a (Ico 0 1)) (hra : Right a)
    (hb : Path b) (hmb : MonotoneOn b (Ico 0 1)) (hrb : Right b)
    (h : ∀ L : Mat ι →L[ℝ] ℝ, ∀ f : ℝ →ᵇ ℝ,
      (∫ s, f (probe L (a s)) ∂uniform) = ∫ s, f (probe L (b s)) ∂uniform) :
    EqOn a b (Ico 0 1) := by
  intro s hs
  have he (u : Mat ι →L[ℝ] ℝ) : probe u (a s) = probe u (b s) :=
    (probe_score u ha hma hra).unique (probe_score u hb hmb hrb) (h u) hs
  ext i j
  let u := (Matrix.entryLinearMap ℝ ℝ (m:=ι) (n:=ι) i j).toContinuousLinearMap
  have d := he u
  have f := he (-u)
  simp only [probe,_root_.neg_apply] at d f
  have hu : ‖-u‖ = ‖u‖ := _root_.norm_neg u
  erw [hu] at f
  change u (a s) = u (b s)
  linarith

end Projection.Ordered
#print axioms Projection.Ordered.probe_mono
#print axioms Projection.Ordered.probe_score
#print axioms Projection.Ordered.identify_paths
