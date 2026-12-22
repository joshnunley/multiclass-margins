import Pursuit.RankedLaw
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
/-! One positive-mass branching level, conditional on its full history. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {Ω Ω' A : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace A]
  {μ : Measure Ω} {μ' : Measure Ω'} {κ : Measure A} {s : ℝ} {f : A → ℝ}
  {p y : Ω → ℕ → A × ℝ} {q : Ω' → ℕ → A × ℝ}

theorem finite_tail [IsProbabilityMeasure κ] (hs : 0 < s) (r : ℝ) :
    intensity s κ (cut univ r) ≠ ∞ := by
  have hm : MeasurableSet (cut (univ : Set A) r) :=
    MeasurableSet.univ.prod measurableSet_Ioi
  rw [intensity,withDensity_apply _ hm,cut,← Measure.prod_restrict]
  unfold rate
  have hi := integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hs) r
  have h := hi.integrable.comp_snd (κ.restrict univ)
  rw [← ofReal_integral_eq_lintegral_ofReal h (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  exact ENNReal.ofReal_ne_top

def dropMark (z : A × ℝ) : Unit × ℝ := ((),z.2)

theorem projected (s : ℝ) (κ : Measure A) [IsProbabilityMeasure κ] :
    MeasurePreserving dropMark (intensity s κ) (intensity s (Measure.dirac ())) := by
  have hm : Measurable (dropMark (A:=A)) := measurable_const.prodMk measurable_snd
  refine ⟨hm,?_⟩
  ext t ht
  let F : Unit × ℝ → ℝ≥0∞ := t.indicator fun _ => 1
  have hF : Measurable F := measurable_const.indicator ht
  have eq (ν : Measure (Unit × ℝ)) : ν t = ∫⁻ z, F z ∂ν := by
    simp [F,lintegral_indicator ht]
  rw [eq,eq (intensity s (Measure.dirac ())),lintegral_map hF hm,
    intensity_eval (F:=fun z => F (dropMark z)) _ _ (hF.comp hm),intensity_eval _ _ hF]
  simp [dropMark]

structure Reorder (μ : Measure Ω) (x y : Ω → ℕ → A × ℝ) : Prop where
  meas : ∀ j, Measurable fun w => y w j
  ranks : ∀ᵐ w ∂μ, y w ∈ ranked A
  perm : ∀ᵐ w ∂μ, ∃ e : Equiv.Perm ℕ, ∀ j, y w j = x w (e j)

variable [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
  (h : FiniteStep s κ f) (hp : PPP μ (intensity s κ) p)
  (hr : Reorder μ (fun w i => shift s κ f (p w i)) y)
include hp hr h

/-- Comparison against a reference ranked process with the tilted mark law. -/
theorem branch_law [StandardBorelSpace A] [Nonempty A]
    (hq : PPP μ' (intensity s (law s κ f)) q)
    (hrq : ∀ᵐ w ∂μ', q w ∈ ranked A) :
    μ.map y = μ'.map q := by
  have := h.probability
  have hy := (hp.mark h.meas).relabel hr.meas hr.perm
  exact hy.ranked_law hq (fun r => finite_tail h.pos _) hr.ranks hrq

/-- The ranked log weights by themselves retain their full joint law,
without comparison to an independently generated marked process. -/
theorem unchanged (hrp : ∀ᵐ w ∂μ, p w ∈ ranked A) :
    μ.map (fun w i => (y w i).2) = μ.map (fun w i => (p w i).2) := by
  have := h.probability
  have hy := ((hp.mark h.meas).relabel hr.meas hr.perm).move (projected _ _)
  have hq := hp.move (projected _ _)
  have he := hy.ranked_law hq (fun _ => finite_tail h.pos _) hr.ranks hrp
  let g (z : ℕ → Unit × ℝ) (i : ℕ) := (z i).2
  have hg : Measurable g := measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd
  have hh := congrArg (Measure.map g) he
  rw [Measure.map_map hg (measurable_pi_lambda _ hy.meas),
    Measure.map_map hg (measurable_pi_lambda _ hq.meas)] at hh
  exact hh
end Projection.Cascade
#print axioms Projection.Cascade.finite_tail
#print axioms Projection.Cascade.projected
#print axioms Projection.Cascade.branch_law
#print axioms Projection.Cascade.unchanged
