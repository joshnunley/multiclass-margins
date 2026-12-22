import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
/-! Conditional replica sampling for one fixed disorder realization.
The coordinate space may include both the old configuration and an
independent terminal Gaussian. -/
noncomputable section
namespace Projection.Replica
open MeasureTheory Filter Set
open scoped ENNReal

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
  {L : X → ℝ} {l u : ℝ}

abbrev copies (μ : Measure X) (I : Type) [Fintype I] : Measure (I → X) :=
  Measure.pi fun _ : I => μ

theorem weight_bounds {m : ℕ} (H : ℝ) (h : Fin m → ℝ) (hb : ∀ i, |h i| ≤ H) :
    Real.exp (-(m:ℝ) * H) ≤ Real.exp (∑ i, h i) ∧
    Real.exp (∑ i, h i) ≤ Real.exp (m * H) := by
  rw [Real.exp_le_exp,Real.exp_le_exp]
  have h₁ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (abs_le.mp (hb i)).1)
  have h₂ := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (abs_le.mp (hb i)).2)
  simpa [Finset.sum_const,nsmul_eq_mul] using And.intro h₁ h₂

theorem prod_bound {I : Type} [Fintype I] (f : I → ℝ)
    (hf : ∀ i, f i ∈ Icc (0:ℝ) u) :
    ‖∏ i, f i‖ ≤ u ^ Fintype.card I := by
  rw [Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg (fun i _ => (hf i).1))]
  simpa using Finset.prod_le_prod (s:=Finset.univ) (fun i _ => (hf i).1) (fun i _ => (hf i).2)

theorem weight_int (hm : Measurable L) (hb : ∀ x, L x ∈ Icc (0:ℝ) u) :
    Integrable L μ :=
  Integrable.of_bound hm.aestronglyMeasurable u <| Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_of_nonneg (hb x).1]
    exact (hb x).2

theorem normalizer_bounds (hl : 0 < l) (hm : Measurable L) (hb : ∀ x, L x ∈ Icc l u) :
    (∫ x, L x ∂μ) ∈ Icc l u := by
  have hi := weight_int (μ:=μ) hm (fun x => ⟨hl.le.trans (hb x).1,(hb x).2⟩)
  exact ⟨by simpa using integral_mono (integrable_const l) hi (fun x => (hb x).1),
    by simpa using integral_mono hi (integrable_const u) (fun x => (hb x).2)⟩

def tilt (μ : Measure X) (L : X → ℝ) : Measure X :=
  μ.withDensity fun x => ENNReal.ofReal (L x / ∫ y, L y ∂μ)

theorem tilt_prob (hl : 0 < l) (hm : Measurable L) (hb : ∀ x, L x ∈ Icc l u) :
    IsProbabilityMeasure (tilt μ L) := by
  have hz := hl.trans_le (normalizer_bounds (μ:=μ) hl hm hb).1
  have hi := weight_int (μ:=μ) hm (fun x => ⟨hl.le.trans (hb x).1,(hb x).2⟩)
  rw [isProbabilityMeasure_iff,tilt,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hi.div_const _)
      (Eventually.of_forall fun x => div_nonneg (hl.le.trans (hb x).1) hz.le),
    integral_div,div_self hz.ne',ENNReal.ofReal_one]

theorem tilt_iid {I : Type} [Fintype I]
    (hl : 0 < l) (hm : Measurable L) (hb : ∀ x, L x ∈ Icc l u) :
    copies (tilt μ L) I = (copies μ I).withDensity
        (fun z => ENNReal.ofReal (∏ i, (L (z i) / ∫ x, L x ∂μ))) := by
  let g (x) := L x / ∫ y, L y ∂μ
  let Z := ∫ x, L x ∂μ
  have hz : 0 < Z := hl.trans_le (normalizer_bounds (μ:=μ) hl hm hb).1
  have gm : Measurable g := hm.div_const _
  have gb (x) : g x ∈ Icc (0:ℝ) (u / Z) :=
    ⟨div_nonneg (hl.le.trans (hb x).1) hz.le,div_le_div_of_nonneg_right (hb x).2 hz.le⟩
  have hi := weight_int (μ:=μ) gm gb
  have hi' : Integrable (fun z : I → X => ∏ i, g (z i)) (copies μ I) :=
    Integrable.of_bound (Finset.measurable_prod _ (fun i _ => gm.comp
      (measurable_pi_apply i))).aestronglyMeasurable _ (Eventually.of_forall
        fun z => prod_bound _ (fun i => gb (z i)))
  have := tilt_prob (μ:=μ) hl hm hb
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi'.restrict (Eventually.of_forall fun z =>
      Finset.prod_nonneg (fun i _ => (gb (z i)).1))]
  change ENNReal.ofReal (∫ z, ∏ i, g (z i) ∂(Measure.pi (fun _ : I => μ)).restrict _) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ : I => g),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg (fun x => (gb x).1))]
  refine Finset.prod_congr rfl ?_
  intro i _
  rw [tilt,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall fun x => (gb x).1)

theorem tilted_test {I : Type} [Fintype I]
    (hl : 0 < l) (hm : Measurable L) (hb : ∀ x, L x ∈ Icc l u)
    (F : (I → X) → ℝ) :
    (∫ z, F z ∂copies (tilt μ L) I) =
    (∫ z, F z * ∏ i, L (z i) ∂copies μ I) * ((∫ x, L x ∂μ) ^ Fintype.card I)⁻¹ := by
  have hz := hl.trans_le (normalizer_bounds (μ:=μ) hl hm hb).1
  have hm' : Measurable (fun z : I → X => ENNReal.ofReal
      (∏ i, L (z i) / ∫ x, L x ∂μ)) :=
    (Finset.measurable_prod _ fun i _ => (hm.comp (measurable_pi_apply i)).div_const
      (∫ x, L x ∂μ)).ennreal_ofReal
  rw [tilt_iid hl hm hb,integral_withDensity_eq_integral_toReal_smul hm'
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => div_nonneg
    (hl.le.trans (hb (z i)).1) hz.le),Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,smul_eq_mul,div_eq_mul_inv,mul_comm _ (F z),mul_assoc]

end Projection.Replica
#print axioms Projection.Replica.weight_bounds
#print axioms Projection.Replica.normalizer_bounds
#print axioms Projection.Replica.tilt_prob
#print axioms Projection.Replica.tilt_iid
#print axioms Projection.Replica.tilted_test
