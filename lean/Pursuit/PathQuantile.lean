import Pursuit.TraceScore
import Pursuit.Grid
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-! Right-continuous ordered paths are identified by scalar test laws,
including at the left endpoint of every jump. No commutation hypothesis. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Observation
variable {a b : ℝ → ℝ}

theorem Score.ordered {s : ℝ} (ha : Score a) (hb : Score b)
    (e : uniform.map a = uniform.map b) (hs : s ∈ Ico (0:ℝ) 1) : b s ≤ a s := by
  by_contra! h
  obtain ⟨v,hv,hv'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((ha.right s hs).tendsto (gt_mem_nhds h))
  obtain ⟨d,hd,he⟩ := exists_between (lt_min hv hs.2)
  have d' := lt_min_iff.mp he
  have hd' : d ∈ Ico (0:ℝ) 1 := ⟨hs.1.trans hd.le,d'.2⟩
  have h₁ : a d < b s := hv' ⟨hd,d'.1⟩
  have e' := congrArg (fun μ : Measure ℝ => μ (Iio (b s))) e
  simp only [Measure.map_apply ha.meas measurableSet_Iio,Measure.map_apply hb.meas measurableSet_Iio] at e'
  have h₂ : volume (Ioc (0:ℝ) d) ≤ uniform (a ⁻¹' Iio (b s)) := by
    rw [uniform,Measure.restrict_apply (ha.meas measurableSet_Iio)]
    apply measure_mono
    intro x hx
    exact ⟨(ha.mono ⟨hx.1.le,hx.2.trans_lt d'.2⟩ hd' hx.2).trans_lt h₁,
      hx.1,hx.2.trans d'.2.le⟩
  have h₃ : uniform (b ⁻¹' Iio (b s)) ≤ volume (Ioc (0:ℝ) s) := by
    rw [uniform,Measure.restrict_apply (hb.meas measurableSet_Iio)]
    apply measure_mono_ae
    filter_upwards [show ∀ᵐ x : ℝ ∂volume, x ≠ 1 by simp [ae_iff]] with x hx
    rintro ⟨h,h'⟩
    exact ⟨h'.1,le_of_not_gt fun ht =>
      (not_lt_of_ge (hb.mono hs ⟨h'.1.le,h'.2.lt_of_ne hx⟩ ht.le)) h⟩
  have q := h₂.trans (e'.le.trans h₃)
  rw [Real.volume_Ioc,Real.volume_Ioc,sub_zero,sub_zero,ENNReal.ofReal_le_ofReal_iff hs.1] at q
  exact hd.not_ge q

theorem Score.unique (ha : Score a) (hb : Score b)
    (h : ∀ f : ℝ →ᵇ ℝ, (∫ s, f (a s) ∂uniform) = ∫ s, f (b s) ∂uniform) :
    EqOn a b (Ico 0 1) := by
  have e : uniform.map a = uniform.map b := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro f
    rw [integral_map ha.meas.aemeasurable f.continuous.aestronglyMeasurable,
      integral_map hb.meas.aemeasurable f.continuous.aestronglyMeasurable,h]
  exact fun _ hs => le_antisymm (hb.ordered ha e.symm hs) (ha.ordered hb e hs)

end Projection.Observation
#print axioms Projection.Observation.Score.ordered
#print axioms Projection.Observation.Score.unique
