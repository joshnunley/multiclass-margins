import Pursuit.LeafDensity
/-! The conditional law on a reweighted tree. New labels are drawn by
the new bare weights. The remaining terminal tilt is separate per draw. -/
open MeasureTheory Set Filter
open scoped ENNReal unitInterval
noncomputable section
namespace Projection.Cascade
open Projection.Replica
variable {X J V : Type} [MeasurableSpace X] [MeasurableSpace J] [MeasurableSpace V]
    [Countable J] [MeasurableSingletonClass J] {μ : Measure X} {ν : Measure V}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

def conditional (ν : Measure V) (p : J → ℝ) (F : J × V → ℝ) :=
  (baseCount ν p).withDensity (fun z => ENNReal.ofReal (F z))

omit [Countable J] [MeasurableSingletonClass J] [IsProbabilityMeasure ν] in
theorem conditional_eq {p q : J → ℝ} {F G : J × V → ℝ}
    (mp : Measurable p) (mq : Measurable q) (mf : Measurable F) (mg : Measurable G)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    (h : ∀ z, p z.1 * F z = q z.1 * G z) :
    conditional ν p F = conditional ν q G := by
  unfold conditional baseCount
  have a : Measurable (fun z : J × V => ENNReal.ofReal (p z.1)) :=
    (mp.comp measurable_fst).ennreal_ofReal
  have b : Measurable (fun z : J × V => ENNReal.ofReal (q z.1)) :=
    (mq.comp measurable_fst).ennreal_ofReal
  refine (withDensity_mul _ a mf.ennreal_ofReal).symm.trans
    (Eq.trans ?_ (withDensity_mul _ b mg.ennreal_ofReal))
  apply withDensity_congr_ae
  filter_upwards with z
  simp only [Pi.mul_apply,← ENNReal.ofReal_mul (hp _),← ENNReal.ofReal_mul (hq _),h]

theorem picked {pick : X → J} (hm : Measurable pick) {p q : J → ℝ}
    (he : ∀ i, (Measure.map pick μ).real {i} = p i) (e : Equiv.Perm J)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i)
    {F G : J × V → ℝ} {L : X × V → ℝ} (mf : Measurable F) (mg : Measurable G)
    (hf : ∀ z, F (e.symm (pick z.1),z.2) = L z / (∫ u, L u ∂μ.prod ν))
    (h : ∀ z, p (e z.1) * F z = q z.1 * G z) :
    MeasurePreserving (fun z => (e.symm (pick z.1),z.2))
      (tilt (μ.prod ν) L) (conditional ν q G) := by
  have a := count_prod_push hm he e ν
  have r := density_push a mf.ennreal_ofReal
  rw [← conditional_eq (measurable_of_countable _) (measurable_of_countable q)
    mf mg (fun i => hp (e i)) hq h]
  have eq : (fun x : X × V => ENNReal.ofReal (L x / ∫ u, L u ∂μ.prod ν)) =
      (fun z => ENNReal.ofReal (F z)) ∘ (fun x => (e.symm (pick x.1),x.2)) := by
    funext x
    exact congrArg ENNReal.ofReal (hf x).symm
  rw [tilt,eq]
  exact r

theorem normalized_weight {w w' z b b' a r : ℝ} (hb : 0 < b) (ht : 0 < b')
    (hz : 0 < z) (hr : 0 < r) (h : w*r = Real.exp a * w') (k : z*b = Real.exp a * b')
    (v : ℝ) : w / b * (v / z) = w' / b' * (v / r) := by
  have e : w*r*b' = w'*(z*b) := by rw [h,k]; ring
  field_simp
  nlinarith [congrArg (· * v) e]
end Projection.Cascade
#print axioms Projection.Cascade.conditional_eq
#print axioms Projection.Cascade.picked
#print axioms Projection.Cascade.normalized_weight
