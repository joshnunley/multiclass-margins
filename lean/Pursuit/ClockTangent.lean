import Pursuit.ClockTerm
/-! The k=2 pair identities suffice after taking the tested horizontal
balance to the limit. No prescribed three-replica law is an input. -/
open MeasureTheory Set Filter Matrix
open scoped ENNReal Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Clock
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s u v : Ω → ℝ} {a q : ℝ → Mat ι} {z ρ : ℝ → ℝ} {a₁ q₁ : Mat ι}

omit [IsProbabilityMeasure μ] in
theorem Triangle.first_law (d : Triangle μ s u v) : MeasurePreserving s μ uniform := by
  refine ⟨d.left.first,?_⟩
  ext A hA
  rw [Measure.map_apply d.left.first hA]
  have e := d.left.rect A univ hA MeasurableSet.univ
  simp only [mem_univ,and_true,measure_univ,mul_one,inter_univ,← two_mul] at e
  exact (ENNReal.mul_right_inj (a:=2) (by norm_num) (by norm_num)).mp e

/-- The two arrays are at fixed test. Main is the second interaction
minus the overlap, denominator is the third interaction. -/
structure Balance (μ : Measure Ω) (s u v : Ω → ℝ) (a q : ℝ → Mat ι)
    (z : ℝ → ℝ) (g : ℝ →ᵇ ℝ) where
  main : ℕ → Mat ι
  denom : ℕ → Mat ι
  finite : Tendsto (fun n => main n - (2:ℝ) • denom n) atTop (𝓝 0)
  pair : Tendsto main atTop (𝓝 (∫ w, g (z (s w)) • mainTerm a q (s w) ∂μ))
  third : Tendsto denom atTop
    (𝓝 (∫ w, g (z (s w)) • Ordered.third a q (s w) (u w) (v w) ∂μ))

theorem Triangle.tested (d : Triangle μ s u v) (ha : Path a) (hq : Path q)
    (hz : Score z) (h : ∀ g, Balance μ s u v a q z g) : Tested z a q := by
  intro g
  have e := sub_eq_zero.mp (tendsto_nhds_unique
    ((h g).pair.sub ((h g).third.const_smul (2:ℝ))) (h g).finite)
  rw [d.third_law ha hq hz g] at e
  have m := ((g.continuous.measurable.comp hz.meas).stronglyMeasurable.smul
    (ha.main_term hq).meas)
  have k := integral_map (μ:=μ) d.first_law.measurable.aemeasurable m.aestronglyMeasurable
  rw [d.first_law.map_eq] at k
  exact k.trans e

theorem Triangle.price (d : Triangle μ s u v) (ha : Path a) (hq : Path q)
    (hra : Right a) (hrq : Right q)
    (ha₁ : Tendsto a (𝓝[<] 1) (𝓝 a₁)) (hq₁ : Tendsto q (𝓝[<] 1) (𝓝 q₁))
    (hb : ∀ x ∈ Ico (0:ℝ) 1, q x ≤ 1)
    (hm : MonotoneOn q (Ico 0 1)) (hρ : Score ρ)
    (hf : ∀ x ∈ Ico (0:ℝ) 1, ∀ y ∈ Ico (0:ℝ) 1, q x = q y → ρ x = ρ y → a x = a y)
    (h : ∀ g, Balance μ s u v a q (score q ρ) g) :
    Price a q (B a q 0) ∧ (1-q₁).PosDef ∧
      1 + a₁ - tail (pair a q) 0 = (1-q₁)⁻¹ :=
  observed_price ha hq hra hrq ha₁ hq₁ hb hm hρ hf
    (d.tested ha hq (score_ok hq hm hrq hρ) h)

end Projection.Clock
#print axioms Projection.Clock.Triangle.first_law
#print axioms Projection.Clock.Triangle.tested
#print axioms Projection.Clock.Triangle.price
