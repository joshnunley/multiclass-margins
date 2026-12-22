import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.MeasureTheory.Constructions.Polish.Basic
/-! The quadratic transport cost to a fixed law, as an infimum over couplings.
For an empirical measure a coupling is the same as a family of laws indexed by
the observations. This gives the bound under a change of the observations and
the bound for a sample split into two parts. -/
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {T : Type*} [MeasurableSpace T] [PseudoEMetricSpace T] [OpensMeasurableSpace T]
  [SecondCountableTopology T]

/-- `π` has marginals `μ` and `ν`. -/
def Couples (π : Measure (T × T)) (μ ν : Measure T) : Prop :=
  π.map Prod.fst = μ ∧ π.map Prod.snd = ν

/-- Squared quadratic Wasserstein distance. -/
def W2sq (μ ν : Measure T) : ℝ≥0∞ :=
  ⨅ (π : Measure (T × T)) (_ : Couples π μ ν), ∫⁻ p, edist p.1 p.2 ^ 2 ∂π

/-- Quadratic Wasserstein distance. -/
def W2 (μ ν : Measure T) : ℝ≥0∞ := W2sq μ ν ^ (1 / 2 : ℝ)

/-- Empirical measure of a finite family. -/
def emp {ι : Type*} [Fintype ι] (w : ι → T) : Measure T :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, Measure.dirac (w i)

theorem W2sq_le {π : Measure (T × T)} {μ ν : Measure T} (h : Couples π μ ν) :
    W2sq μ ν ≤ ∫⁻ p, edist p.1 p.2 ^ 2 ∂π := iInf₂_le π h

theorem W2_sq (μ ν : Measure T) : W2 μ ν ^ 2 = W2sq μ ν := by
  rw [W2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num

variable {ι : Type*} [Fintype ι]

theorem card_inv_mul (h : Nonempty ι) : (Fintype.card ι : ℝ≥0∞)⁻¹ * Fintype.card ι = 1 :=
  ENNReal.inv_mul_cancel (by simp) (ENNReal.natCast_ne_top _)

theorem lintegral_emp (w : ι → T) {f : T → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂(emp w) = (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, f (w i) := by
  rw [emp, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  simp [lintegral_dirac' _ hf]

instance emp_prob [Nonempty ι] (w : ι → T) : IsProbabilityMeasure (emp w) := ⟨by
  simp only [emp, Measure.smul_apply, Measure.finsetSum_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
  exact card_inv_mul inferInstance⟩

/-- A family of laws whose average is `ν`. -/
structure Family (ι : Type*) [Fintype ι] (ν : Measure T) where
  law : ι → Measure T
  prob : ∀ i, IsProbabilityMeasure (law i)
  average : (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, law i = ν

attribute [instance] Family.prob

/-- Cost of moving the observations along a family. -/
def Family.cost {ν : Measure T} (κ : Family ι ν) (w : ι → T) : ℝ≥0∞ :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, edist (w i) y ^ 2 ∂(κ.law i)

/-- The coupling given by a family. -/
def Family.plan {ν : Measure T} (κ : Family ι ν) (w : ι → T) : Measure (T × T) :=
  (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, (κ.law i).map (fun y => (w i, y))

theorem Family.couples {ν : Measure T} (κ : Family ι ν) (w : ι → T) :
    Couples (κ.plan w) (emp w) ν := by
  have hm (i : ι) : Measurable (fun y : T => (w i, y)) := measurable_const.prodMk measurable_id
  constructor
  · ext s hs
    rw [Measure.map_apply measurable_fst hs, plan, emp]
    simp only [Measure.smul_apply, Measure.finsetSum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hm i) (measurable_fst hs), Measure.dirac_apply' _ hs]
    by_cases h : w i ∈ s <;> simp [preimage, h]
  · ext s hs
    have e := congrArg (fun m : Measure T => m s) κ.average
    simp only [Measure.smul_apply, Measure.finsetSum_apply] at e
    rw [Measure.map_apply measurable_snd hs, plan, ← e]
    simp only [Measure.smul_apply, Measure.finsetSum_apply]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Measure.map_apply (hm i) (measurable_snd hs)]
    rfl

theorem Family.lintegral_plan {ν : Measure T} (κ : Family ι ν) (w : ι → T) {f : T × T → ℝ≥0∞}
    (hf : Measurable f) : ∫⁻ p, f p ∂(κ.plan w) =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, f (w i, y) ∂(κ.law i) := by
  rw [plan, lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  exact lintegral_map hf (measurable_const.prodMk measurable_id)

theorem measurable_sqdist : Measurable (fun p : T × T => edist p.1 p.2 ^ 2) :=
  (measurable_edist).pow_const 2

theorem W2sq_emp_le {ν : Measure T} (κ : Family ι ν) (w : ι → T) : W2sq (emp w) ν ≤ κ.cost w := by
  refine (W2sq_le (κ.couples w)).trans (le_of_eq ?_)
  rw [κ.lintegral_plan w measurable_sqdist, Family.cost]

/-- Every coupling of an empirical measure comes from a family. -/
theorem exists_family [StandardBorelSpace T] [Nonempty ι] {ν : Measure T} {w : ι → T}
    {π : Measure (T × T)} (h : Couples π (emp w) ν) :
    ∃ κ : Family ι ν, ∫⁻ p, edist p.1 p.2 ^ 2 ∂π = κ.cost w := by
  have : Nonempty T := ⟨w (Classical.arbitrary ι)⟩
  have hp : IsProbabilityMeasure π := by
    have := emp_prob w
    rw [← h.1] at this
    exact ⟨by simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using this.measure_univ⟩
  have hd : (emp w) ⊗ₘ π.condKernel = π := by
    have := π.disintegrate π.condKernel
    rwa [Measure.fst, h.1] at this
  have key {f : T × T → ℝ≥0∞} (hf : Measurable f) : ∫⁻ p, f p ∂π =
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, f (w i, y) ∂(π.condKernel (w i)) := by
    conv_lhs => rw [← hd]
    rw [Measure.lintegral_compProd hf, lintegral_emp w hf.lintegral_kernel_prod_right']
  refine ⟨⟨fun i => π.condKernel (w i), fun i => inferInstance, ?_⟩, key measurable_sqdist⟩
  ext s hs
  rw [← h.2, Measure.map_apply measurable_snd hs, ← lintegral_indicator_one (measurable_snd hs),
    key (measurable_one.indicator (measurable_snd hs))]
  simp only [Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← lintegral_indicator_one hs]
  rfl

/-- Change of the observations with the same indices. -/
theorem W2_emp_change [StandardBorelSpace T] [Nonempty ι] (ν : Measure T) (w v : ι → T) :
    W2 (emp w) ν ≤ ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, edist (w i) (v i) ^ 2) ^ (1 / 2 : ℝ) +
      W2 (emp v) ν := by
  have main (κ : Family ι ν) : κ.cost w ^ (1 / 2 : ℝ) ≤
      ((Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, edist (w i) (v i) ^ 2) ^ (1 / 2 : ℝ) +
        κ.cost v ^ (1 / 2 : ℝ) := by
    let P : Measure ((T × T) × T) :=
      (Fintype.card ι : ℝ≥0∞)⁻¹ • ∑ i, (κ.law i).map (fun y => ((w i, v i), y))
    have hP {f : (T × T) × T → ℝ≥0∞} (hf : Measurable f) : ∫⁻ p, f p ∂P =
        (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i, ∫⁻ y, f ((w i, v i), y) ∂(κ.law i) := by
      rw [lintegral_smul_measure, lintegral_finsetSum_measure, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      exact lintegral_map hf (measurable_const.prodMk measurable_id)
    let f (p : (T × T) × T) : ℝ≥0∞ := edist p.1.1 p.1.2
    let g (p : (T × T) × T) : ℝ≥0∞ := edist p.1.2 p.2
    have hf : Measurable f := measurable_edist.comp measurable_fst
    have hg : Measurable g := (measurable_snd.comp measurable_fst).edist measurable_snd
    have hm := ENNReal.lintegral_Lp_add_le (μ := P) hf.aemeasurable hg.aemeasurable (p := 2) one_le_two
    simp only [ENNReal.rpow_two, Pi.add_apply] at hm
    rw [hP (f := fun a => (f a + g a) ^ 2) ((hf.add hg).pow_const 2), hP (hf.pow_const 2), hP (hg.pow_const 2)] at hm
    simp only [f, g, lintegral_const, measure_univ, mul_one] at hm
    refine le_trans (ENNReal.rpow_le_rpow ?_ (by norm_num)) hm
    refine mul_le_mul_right (Finset.sum_le_sum fun i _ => lintegral_mono fun y => ?_) _
    exact pow_le_pow_left' (edist_triangle _ _ _) 2
  have hinf : W2 (emp v) ν = ⨅ (π : Measure (T × T)) (_ : Couples π (emp v) ν),
      (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) ^ (1 / 2 : ℝ) := by
    exact (ENNReal.orderIsoRpow (1 / 2 : ℝ) (by norm_num)).map_iInf₂
      (fun (π : Measure (T × T)) (_ : Couples π (emp v) ν) => ∫⁻ p, edist p.1 p.2 ^ 2 ∂π)
  rw [hinf, ENNReal.add_iInf₂]
  · refine le_iInf₂ fun π hπ => ?_
    obtain ⟨κ, hκ⟩ := exists_family hπ
    rw [hκ]
    exact (ENNReal.rpow_le_rpow (W2sq_emp_le κ w) (by norm_num)).trans (main κ)

theorem sum_split {M : Type*} [AddCommMonoid M] [DecidableEq ι] (S : Finset ι) (F : ι → M) :
    ∑ i, F i = ∑ i : S, F i + ∑ i ∈ Sᶜ, F i := by
  rw [← Finset.sum_add_sum_compl S, Finset.sum_coe_sort S F]

/-- Split the sample. The part outside `S` is moved to `ν` independently. -/
theorem W2sq_emp_split [StandardBorelSpace T] [DecidableEq ι] {ν : Measure T} [IsProbabilityMeasure ν]
    (w : ι → T) (S : Finset ι) (hS : S.Nonempty) :
    W2sq (emp w) ν ≤ W2sq (emp (fun i : S => w i)) ν +
      (Fintype.card ι : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ∫⁻ y, edist (w i) y ^ 2 ∂ν := by
  have : Nonempty S := hS.to_subtype
  have hι : Nonempty ι := ⟨hS.choose⟩
  set n : ℝ≥0∞ := (Fintype.card ι : ℝ≥0∞) with hn
  have hcard : (S.card : ℝ≥0∞) + (Sᶜ.card : ℝ≥0∞) = n := by
    rw [hn, ← Nat.cast_add, Finset.card_add_card_compl]
  conv_rhs => rw [W2sq]
  rw [ENNReal.iInf₂_add]
  refine le_iInf₂ fun π hπ => ?_
  obtain ⟨κ, hκ⟩ := exists_family hπ
  have hs0 : (S.card : ℝ≥0∞) ≠ 0 := by simpa using hS.ne_empty
  have hav : ∑ i : S, κ.law i = (S.card : ℝ≥0∞) • ν := by
    have e := congrArg (fun m : Measure T => (S.card : ℝ≥0∞) • m) κ.average
    simp only [Fintype.card_coe, smul_smul,
      ENNReal.mul_inv_cancel hs0 (ENNReal.natCast_ne_top _), one_smul] at e
    exact e
  let L (i : ι) : Measure T := if h : i ∈ S then κ.law ⟨i, h⟩ else ν
  have hLin (i : S) : L i = κ.law i := by simp [L]
  have hLout {i : ι} (h : i ∈ Sᶜ) : L i = ν := by simp [L, Finset.mem_compl.mp h]
  let κ' : Family ι ν := ⟨L, fun i => by
      by_cases h : i ∈ S
      · simp only [L, h, dite_true]; infer_instance
      · simp only [L, h, dite_false]; infer_instance, by
    rw [sum_split S L, Finset.sum_congr rfl fun i _ => hLin i, hav,
      Finset.sum_congr rfl fun i hi => hLout hi, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ≥0∞,
      ← add_smul, hcard, smul_smul, card_inv_mul hι, one_smul]⟩
  refine (W2sq_emp_le κ' w).trans ?_
  rw [hκ, Family.cost, Family.cost, sum_split S, mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · rw [Finset.sum_congr rfl fun i _ => by rw [show κ'.law i = κ.law i from hLin i]]
    refine mul_le_mul_left ?_ _
    rw [ENNReal.inv_le_inv, Fintype.card_coe]
    exact_mod_cast Finset.card_le_univ S
  · rw [Finset.sum_congr rfl fun i hi => by rw [show κ'.law i = ν from hLout hi]]

end Projection.Law
#print axioms Projection.Law.W2sq_emp_le
#print axioms Projection.Law.exists_family
#print axioms Projection.Law.W2_emp_change
#print axioms Projection.Law.W2sq_emp_split
