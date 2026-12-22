import Pursuit.LeafSamples
/-! Countable-path densities relative to a fixed sigma-finite measure.
This permits annealed tests without a measurable permutation selection. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
open Projection.Replica
variable {X : Type} [MeasurableSpace X] {μ ρ : Measure X} [SigmaFinite μ]

theorem iid_density {g : X → ℝ} (hm : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (h : ρ = μ.withDensity fun x => ENNReal.ofReal (g x))
    [IsProbabilityMeasure ρ] (k : ℕ) :
    copies ρ (Fin k) = (copies μ (Fin k)).withDensity
      (fun z => ENNReal.ofReal (∏ i, g (z i))) := by
  have hi : Integrable g μ := by
    have he := measure_univ (μ:=ρ)
    rw [h,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ] at he
    exact ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall hp)).mpr (by rw [he]; simp)⟩
  have hprod : Integrable (fun z : Fin k → X => ∏ i, g (z i)) (copies μ (Fin k)) :=
    Integrable.fintype_prod (f:=fun _ => g) (fun _ => hi)
  apply Measure.pi_eq
  intro s hs
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hprod.restrict
      (Eventually.of_forall fun z => Finset.prod_nonneg (fun i _ => hp (z i)))]
  change ENNReal.ofReal (∫ z, ∏ i, g (z i) ∂(Measure.pi (fun _ : Fin k => μ)).restrict _) = _
  rw [Measure.restrict_pi_pi,integral_fintype_prod_eq_prod (fun _ : Fin k => g),
    ENNReal.ofReal_prod_of_nonneg (fun i _ => integral_nonneg hp)]
  apply Finset.prod_congr rfl
  intro i _
  rw [h,withDensity_apply _ (hs i)]
  exact ofReal_integral_eq_lintegral_ofReal hi.restrict (Eventually.of_forall hp)

theorem iid_mean {g : X → ℝ} (hm : Measurable g) (hp : ∀ x, 0 ≤ g x)
    (h : ρ = μ.withDensity fun x => ENNReal.ofReal (g x))
    [IsProbabilityMeasure ρ] (k : ℕ) (F : (Fin k → X) → ℝ) :
    (∫ z, F z ∂copies ρ (Fin k)) =
      ∫ z, (∏ i, g (z i)) * F z ∂copies μ (Fin k) := by
  have a : Measurable (fun z : Fin k → X => ∏ i, g (z i)) :=
    Finset.measurable_prod _ fun i _ => hm.comp (measurable_pi_apply i)
  rw [iid_density hm hp h k,integral_withDensity_eq_integral_toReal_smul a.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with z
  rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun i _ => hp _),smul_eq_mul]

end Projection.Cascade
#print axioms Projection.Cascade.iid_density
#print axioms Projection.Cascade.iid_mean
