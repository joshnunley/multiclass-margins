import Pursuit.RightLimits
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ}

theorem equation_of_response (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1)) (hra : Right a) (hrq : Right q)
    (h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), q t = response a q t) :
    Equation a q := by
  intro s hs
  have hb : Right (B a q) := fun t ht =>
    (continuousWithinAt_const.add (right_tail ha t ht)).add
      (continuousWithinAt_id.smul (hra t ht))
  have hr : Right (fun t => a t*(1-tail q t) - head (pair a q) t) := fun t ht =>
    ((hra t ht).mul (continuousWithinAt_const.sub (right_tail hq t ht))).sub (right_head hp t ht)
  refine tendsto_nhds_unique_of_frequently_eq ((hb s hs).mul (hrq s hs)) (hr s hs)
    (freq_right hs ?_)
  filter_upwards [h,ae_restrict_mem measurableSet_Ioc] with t he ht
  rw [response_formula (Ioc_subset_Icc_self ht) ha hq hp] at he
  have he' := (eq_sub_iff_add_eq.mp he)
  exact add_left_cancel he'

/-- The deterministic conclusion of the three-replica calculation.
The statistical input is the conditional equation almost everywhere. -/
theorem tangent_inverse (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1)) (hra : Right a) (hrq : Right q)
    (h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), q t = response a q t) :
    (∀ t ∈ Ico (0:ℝ) 1, B a q t * C q t = 1 ∧ B a q t = (C q t)⁻¹) ∧
    q 0 = (B a q 0)⁻¹ * a 0 * (B a q 0)⁻¹ := by
  have he := equation_of_response ha hq hp hra hrq h
  exact ⟨fun _ ht => ⟨he.product ha hq hp ht,he.inverse ha hq hp ht⟩,he.initial ha hq hp⟩

end Projection.Ordered
#print axioms Projection.Ordered.equation_of_response
#print axioms Projection.Ordered.tangent_inverse
