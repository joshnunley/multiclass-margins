import Pursuit.PriceSquare
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
/-! Only one-sided derivatives of primitives. The paths may have jumps. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Pressure.Direct
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] {a : Curves ι} {s : ℝ}

theorem cont (ha : Path a) : ContinuousOn (head a) (Icc 0 1) := by
  have h : IntegrableOn a (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact (integrableOn_Icc_iff_integrableOn_Ioc (f := a) (a := (0:ℝ)) (by finiteness)).mpr ha.int
  have ht := intervalIntegral.continuousOn_primitive_interval h
  rw [uIcc_of_le zero_le_one] at ht
  exact ht.congr (fun _ hv => (intervalIntegral.integral_of_le hv.1).symm)

theorem deriv (ha : Path a) (hr : Right a) (hs : s ∈ Ico (0:ℝ) 1) :
    HasDerivWithinAt (head a) (a s) (Ici s) s := by
  have hi := (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.1).mpr
    (ha.int.mono_set (Ioc_subset_Ioc_right hs.2.le))
  have hd := intervalIntegral.integral_hasDerivWithinAt_right (s := Ici s)
    hi ha.meas.stronglyMeasurableAtFilter (hr _ hs)
  refine hd.congr_of_eventuallyEq ?_ (intervalIntegral.integral_of_le hs.1).symm
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (intervalIntegral.integral_of_le (hs.1.trans ht)).symm

theorem avg (ha : Path a) (hr : Right a) :
    Tendsto (fun s : ℝ => s⁻¹ • head a s) (𝓝[>] 0) (𝓝 (a 0)) := by
  have h := (deriv ha hr ⟨le_rfl,zero_lt_one⟩).mono Ioi_subset_Ici_self
  have e := (hasDerivWithinAt_iff_tendsto_slope' (by simp : (0:ℝ) ∉ Ioi 0)).mp h
  apply e.congr'
  filter_upwards with t
  simp [slope_def_module,head]

theorem tr_deriv {X : Mat ι} (ha : HasDerivWithinAt a X (Ici s) s) :
    HasDerivWithinAt (fun r => trace (a r)) (trace X) (Ici s) s :=
  (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt s ha

omit [DecidableEq ι] in
theorem tr_cont {S : Set ℝ} (ha : ContinuousOn a S) :
    ContinuousOn (fun s => trace (a s)) S :=
  (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.continuous.comp_continuousOn ha

omit [DecidableEq ι] in
theorem tr_lim {X : Mat ι} (ha : Tendsto a (𝓝[>] 0) (𝓝 X)) :
    Tendsto (fun s => trace (a s)) (𝓝[>] 0) (𝓝 (trace X)) :=
  ((Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap.continuous.tendsto X).comp ha
end Projection.Pressure.Direct
#print axioms Projection.Pressure.Direct.deriv
#print axioms Projection.Pressure.Direct.avg
