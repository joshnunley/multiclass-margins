import Pursuit.LeafLaw
import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Representation
/-! A measurable random leaf draw using only the old tree and a uniform seed.
Off the full-measure domain of normalized weights use a fixed atom. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade
variable {J B : Type} [MeasurableSpace J] [MeasurableSpace B] [StandardBorelSpace J]
    [Nonempty J] [Countable J] {ρ : Measure B}

structure Draw (ρ : Measure B) (p : B → J → ℝ) where
  pick : B → I → J
  meas : Measurable (Function.uncurry pick)
  law : ∀ᵐ b ∂ρ, ∀ i, (Measure.map (pick b) volume).real {i} = p b i

theorem draw_exists {p : B → J → ℝ}
    (hm : ∀ i, Measurable (fun b => p b i))
    (hp : ∀ᵐ b ∂ρ, (∀ i, 0 ≤ p b i) ∧ (∑' i, p b i) = 1) :
    Nonempty (Draw ρ p) := by
  classical
  let f (b : B) (i : J) := ENNReal.ofReal (p b i)
  have mf : Measurable (Function.uncurry f) :=
    measurable_from_prod_countable_left fun i => (hm i).ennreal_ofReal
  let E := {b | (∑' i, f b i) = 1}
  have mE : MeasurableSet E := measurableSet_eq_fun
    (Measurable.tsum (fun i => (hm i).ennreal_ofReal)) measurable_const
  have he : ∀ᵐ b ∂ρ, b ∈ E := by
    filter_upwards [hp] with b hb
    have h : Summable (p b) := by
      by_contra hn
      simpa [tsum_eq_zero_of_not_summable hn] using hb.2
    change (∑' i, ENNReal.ofReal (p b i)) = 1
    rw [← ENNReal.ofReal_tsum_of_nonneg hb.1 h,hb.2,ENNReal.ofReal_one]
  let κ := Kernel.withDensity (Kernel.const B Measure.count) f
  let k := Kernel.piecewise mE κ (Kernel.const B (Measure.dirac (Classical.arbitrary J)))
  have hk (b : B) (h : b ∈ E) : k b = Measure.count.withDensity (f b) := by
    simp only [k,Kernel.piecewise_apply,if_pos h,κ,Kernel.withDensity_apply _ mf,Kernel.const_apply]
  have : IsMarkovKernel k := by
    refine ⟨fun b => ⟨?_⟩⟩
    by_cases h : b ∈ E
    · rw [hk b h,withDensity_apply _ MeasurableSet.univ,setLIntegral_univ,lintegral_count]
      exact h
    · simp [k,Kernel.piecewise_apply,h]
  obtain ⟨F,mF,hF⟩ := k.exists_measurable_map_eq_unitInterval
  refine ⟨⟨F,mF,?_⟩⟩
  filter_upwards [he,hp] with b hb hn
  intro i
  rw [hF,hk b hb,Measure.real,withDensity_apply _ (measurableSet_singleton _),
    lintegral_singleton,Measure.count_singleton,mul_one,ENNReal.toReal_ofReal (hn.1 i)]

end Projection.Cascade
#print axioms Projection.Cascade.draw_exists
