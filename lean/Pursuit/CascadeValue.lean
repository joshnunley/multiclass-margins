import Pursuit.CascadeRoot
import Pursuit.Insertion
/-! Uniform fluctuation control and interface to one restored observation. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Cascade
open Projection.Replica
variable {P A B : Type} [MeasurableSpace P] [MeasurableSpace A] [MeasurableSpace B] {t : ℝ}
variable (d : Family P A B t) (σ : Measure P) [IsProbabilityMeasure σ]

theorem Family.fluctuation :
    (∫ z, d.err z ^ 2 ∂σ ⊗ₘ d.original) ≤ 4 * ∫ b, Real.log (d.mass b) ^ 2 ∂d.bare := by
  obtain ⟨m,n⟩ := d.coupled σ
  let g (b) := Real.log (d.mass b) ^ 2
  have mg : Measurable g := d.moments.meas.log.pow_const _
  have hi : Integrable g d.bare := d.moments.square.integrable_sq
  have a := m.integrable_comp_of_integrable hi
  have b := n.integrable_comp_of_integrable hi
  have hc : (∫ z, d.err z ^ 2 ∂σ ⊗ₘ d.original) ≤
      ∫ z, 2 * (g (d.forget z.2) + g (d.shifted z)) ∂σ ⊗ₘ d.original := by
    apply integral_mono_ae (d.centered σ).1.integrable_sq ((a.add b).const_mul _)
    filter_upwards [d.change σ] with z hz
    rw [hz,Family.changed,Family.priorMass]
    dsimp only [g,Pi.add_apply,Function.comp_apply]
    nlinarith [sq_nonneg (Real.log (d.mass (d.forget z.2)) + Real.log (d.mass (d.shifted z)))]
  erw [integral_const_mul,integral_add a b,d.common σ m g mg,d.common σ n g mg] at hc
  unfold g at hc
  linarith

variable {l u : ℝ} (b : System l u)

/-- A realization of the untilted reference cascade and the two
unnormalized totals, before taking log or averaging. -/
structure Reference (b : System l u) where
  P : Type
  A : Type
  B : Type
  [p : MeasurableSpace P]
  [a : MeasurableSpace A]
  [g : MeasurableSpace B]
  t : ℝ
  d : Family P A B t
  σ : Measure P
  [prob : IsProbabilityMeasure σ]
  integrable : Integrable d.energy σ
  sample : b.Worlds → P × A
  law : MeasurePreserving sample b.noise (σ ⊗ₘ d.original)
  weighted : ∀ᵐ z ∂b.noise, b.Z z * d.priorMass (sample z) = d.weighted (sample z).1 (sample z).2

attribute [instance] Reference.p Reference.a Reference.g Reference.prob

def Reference.target {b : System l u} (r : Reference b) := ∫ p, r.d.energy p ∂r.σ

theorem Reference.value {b : System l u} (r : Reference b) : logChange b = r.target := by
  have m := (r.d.coupled r.σ).1
  have hp : ∀ᵐ z ∂b.noise, 0 < r.d.priorMass (r.sample z) :=
    (m.comp r.law).quasiMeasurePreserving.ae r.d.moments.pos
  have e : (fun z => Real.log (b.Z z)) =ᵐ[b.noise] r.d.increase ∘ r.sample := by
    filter_upwards [r.weighted,hp] with z hz ht
    rw [Function.comp_apply,Family.increase,←hz,mul_div_cancel_right₀ _ ht.ne']
  have h : Measurable r.d.increase :=
    (r.d.mw.div (r.d.moments.meas.comp m.measurable)).log
  rw [logChange,integral_congr_ae e]
  exact (integral_map r.law.measurable.aemeasurable h.aestronglyMeasurable).symm.trans
    (by rw [r.law.map_eq]; exact r.d.log_value _ r.integrable)

theorem row_value {a b : ℕ → System l u} {φ : ℝ}
    (r : ∀ n, Reference (b n))
    (h : ∀ k, Comparison (a:=a) (b:=b) (fun n => (a n).unitTest)
      (fun n => (b n).unitTest) k)
    (ht : Tendsto (fun n => (r n).target) atTop (𝓝 φ)) :
    Tendsto (fun n => logChange (a n)) atTop (𝓝 φ) :=
  transfer (log_insertion h) (fun n => (r n).value) ht

end Projection.Cascade
#print axioms Projection.Cascade.Family.fluctuation
#print axioms Projection.Cascade.Reference.value
#print axioms Projection.Cascade.row_value
