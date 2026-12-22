import Pursuit.Wass
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Measure.Prod
/-! A coupling of two laws from a soft partition. Mass is matched inside each
small cell and the unmatched parts are coupled independently. -/
open MeasureTheory Set
open scoped ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

theorem sq_add_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  by_cases ha : a = ⊤
  · simp [ha]
  by_cases hb : b = ⊤
  · simp [hb]
  lift a to NNReal using ha
  lift b to NNReal using hb
  have h : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
    rw [← mul_add]; exact add_sq_le
  exact_mod_cast h

variable {T : Type*} [MeasurableSpace T] [PseudoEMetricSpace T] [OpensMeasurableSpace T]
  [SecondCountableTopology T]

theorem edist_sq_le (x y o : T) : edist x y ^ 2 ≤ 2 * edist x o ^ 2 + 2 * edist y o ^ 2 :=
  (pow_le_pow_left' (edist_triangle_right x y o) 2).trans (sq_add_le _ _)

variable {J : Type*} [Fintype J]

/-- The part of `μ` left after removing the fraction `c j` of each cell. -/
def rest (μ : Measure T) (φ : J → T → ℝ≥0∞) (c : J → ℝ≥0∞) : Measure T :=
  μ.withDensity (fun x => 1 - ∑ j, c j * φ j x)

variable {φ : J → T → ℝ≥0∞} (hm : ∀ j, Measurable (φ j)) (hs : ∀ x, ∑ j, φ j x ≤ 1)
include hm hs

theorem used_le {c : J → ℝ≥0∞} (hc : ∀ j, c j ≤ 1) (x : T) : ∑ j, c j * φ j x ≤ 1 :=
  (Finset.sum_le_sum fun j _ => (mul_le_mul_left (hc j) _).trans (one_mul _).le).trans (hs x)

theorem rest_add (μ : Measure T) {c : J → ℝ≥0∞} (hc : ∀ j, c j ≤ 1) :
    ∑ j, c j • μ.withDensity (φ j) + rest μ φ c = μ := by
  have hu : Measurable (fun x => ∑ j, c j * φ j x) :=
    Finset.measurable_sum _ fun j _ => (hm j).const_mul _
  ext s h
  simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, rest,
    withDensity_apply _ h]
  simp_rw [← lintegral_const_mul _ (hm _)]
  rw [← lintegral_finsetSum _ (fun j _ => (hm j).const_mul _), ← lintegral_add_left hu]
  simp_rw [add_tsub_cancel_of_le (used_le hm hs hc _)]
  simp

theorem rest_mass (μ : Measure T) [IsProbabilityMeasure μ] {c m : J → ℝ≥0∞} (hc : ∀ j, c j ≤ 1)
    (h : ∀ j, c j * ∫⁻ x, φ j x ∂μ = m j) : ∑ j, m j + rest μ φ c univ = 1 := by
  have e := congrArg (fun k : Measure T => k univ) (rest_add hm hs μ hc)
  simp only [Measure.add_apply, Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, measure_univ, h] at e
  exact e

theorem rest_le (μ : Measure T) (c : J → ℝ≥0∞) : rest μ φ c ≤ μ := by
  have hu : Measurable (fun x => ∑ j, c j * φ j x) :=
    Finset.measurable_sum _ fun j _ => (hm j).const_mul _
  refine Measure.le_iff.mpr fun s h => ?_
  rw [rest, withDensity_apply _ h]
  calc ∫⁻ x in s, (1 - ∑ j, c j * φ j x) ∂μ ≤ ∫⁻ _ in s, 1 ∂μ :=
        lintegral_mono fun x => tsub_le_self
    _ = μ s := by simp

/-- Cost of the soft coupling. The first law must lie in a ball of radius `R`. -/
theorem soft_coupling {μ ν : Measure T} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {ε τ R : ℝ≥0∞} (o : T) (hd : ∀ j x y, φ j x ≠ 0 → φ j y ≠ 0 → edist x y ≤ ε)
    (hμ : ∀ᵐ x ∂μ, edist x o ≤ R)
    (hτ : 1 ≤ ∑ j, min (∫⁻ x, φ j x ∂μ) (∫⁻ x, φ j x ∂ν) + τ) :
    W2sq μ ν ≤ ε ^ 2 + 2 * (R ^ 2 * τ) +
      2 * ((∫⁻ y in {y | R < edist y o}, edist y o ^ 2 ∂ν) + R ^ 2 * τ) := by
  set A : J → ℝ≥0∞ := fun j => ∫⁻ x, φ j x ∂μ with hA
  set B : J → ℝ≥0∞ := fun j => ∫⁻ x, φ j x ∂ν with hB
  set m : J → ℝ≥0∞ := fun j => min (A j) (B j) with hmdef
  have small (ρ : Measure T) [IsProbabilityMeasure ρ] (j) : ∫⁻ x, φ j x ∂ρ ≤ 1 := by
    calc ∫⁻ x, φ j x ∂ρ ≤ ∫⁻ _, 1 ∂ρ := lintegral_mono fun x =>
          (Finset.single_le_sum (f := fun i => φ i x) (fun i _ => zero_le) (Finset.mem_univ j)).trans (hs x)
      _ = 1 := by simp
  have hAt (j) : A j ≠ ⊤ := ((small μ j).trans_lt ENNReal.one_lt_top).ne
  have hBt (j) : B j ≠ ⊤ := ((small ν j).trans_lt ENNReal.one_lt_top).ne
  let c (j) := m j / A j
  let d (j) := m j / B j
  have hc (j) : c j ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_left _ _)
  have hd' (j) : d j ≤ 1 := ENNReal.div_le_of_le_mul (by rw [one_mul]; exact min_le_right _ _)
  have cA (j) : c j * A j = m j := by
    by_cases h : A j = 0
    · simp [c, hmdef, h]
    · exact ENNReal.div_mul_cancel h (hAt j)
  have dB (j) : d j * B j = m j := by
    by_cases h : B j = 0
    · simp [d, hmdef, h]
    · exact ENNReal.div_mul_cancel h (hBt j)
  let a := rest μ φ c
  let b := rest ν φ d
  have ha := rest_mass hm hs μ hc cA
  have hb := rest_mass hm hs ν hd' dB
  have hmt : ∑ j, m j ≠ ⊤ := by
    apply ne_of_lt
    calc ∑ j, m j ≤ ∑ j, m j + a univ := le_self_add
      _ = 1 := ha
      _ < ⊤ := ENNReal.one_lt_top
  have hab : a univ = b univ := (ENNReal.add_right_inj hmt).mp (ha.trans hb.symm)
  set t := a univ with ht
  have ht1 : t ≤ 1 := by rw [← ha]; exact le_add_self
  have htt : t ≠ ⊤ := (ht1.trans_lt ENNReal.one_lt_top).ne
  have hττ : t ≤ τ := by
    have : ∑ j, m j + t ≤ ∑ j, m j + τ := by rw [ha]; exact hτ
    exact (ENNReal.add_le_add_iff_left hmt).mp this
  have fa : IsFiniteMeasure a := ⟨by rw [← ht]; exact htt.lt_top⟩
  have fb : IsFiniteMeasure b := ⟨by rw [← hab]; exact htt.lt_top⟩
  have fA (j) : IsFiniteMeasure (μ.withDensity (φ j)) := isFiniteMeasure_withDensity (hAt j)
  have fB (j) : IsFiniteMeasure (ν.withDensity (φ j)) := isFiniteMeasure_withDensity (hBt j)
  have uA (j) : (μ.withDensity (φ j)) univ = A j := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have uB (j) : (ν.withDensity (φ j)) univ = B j := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  let e (j) := c j / B j
  have eB (j) : e j * B j = c j := by
    by_cases h : B j = 0
    · simp [e, c, hmdef, h]
    · exact ENNReal.div_mul_cancel h (hBt j)
  have eA (j) : e j * A j = d j := by
    by_cases h : A j = 0
    · simp [d, hmdef, h]
    · by_cases h' : B j = 0
      · simp [e, c, d, hmdef, h']
      · simp only [e, c, d, div_eq_mul_inv]
        rw [mul_right_comm, mul_right_comm (m j), mul_assoc (m j), ENNReal.mul_inv_cancel h (hAt j), mul_one]
  let π : Measure (T × T) :=
    ∑ j, e j • ((μ.withDensity (φ j)).prod (ν.withDensity (φ j))) + t⁻¹ • (a.prod b)
  have za : t = 0 → a = 0 := fun h => Measure.measure_univ_eq_zero.mp (ht.symm.trans h)
  have zb : t = 0 → b = 0 := fun h => Measure.measure_univ_eq_zero.mp (hab.symm.trans h)
  have hπ : Couples π μ ν := by
    constructor
    · conv_rhs => rw [← rest_add hm hs μ hc]
      rw [Measure.map_add _ _ measurable_fst, Measure.map_finset_sum measurable_fst.aemeasurable]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Measure.map_smul, Measure.map_fst_prod, uB, smul_smul, eB]
      · rw [Measure.map_smul, Measure.map_fst_prod, ← hab, smul_smul]
        by_cases h : t = 0
        · change _ = a; rw [za h, smul_zero]
        · rw [ENNReal.inv_mul_cancel h htt, one_smul]
    · conv_rhs => rw [← rest_add hm hs ν hd']
      rw [Measure.map_add _ _ measurable_snd, Measure.map_finset_sum measurable_snd.aemeasurable]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [Measure.map_smul, Measure.map_snd_prod, uA, smul_smul, eA]
      · rw [Measure.map_smul, Measure.map_snd_prod, ← ht, smul_smul]
        by_cases h : t = 0
        · change _ = b; rw [zb h, smul_zero]
        · rw [ENNReal.inv_mul_cancel h htt, one_smul]
  have cell (j) : ∫⁻ p, edist p.1 p.2 ^ 2 ∂((μ.withDensity (φ j)).prod (ν.withDensity (φ j))) ≤
      ε ^ 2 * (A j * B j) := by
    have hφ : Measurable (fun z : T × T => φ j z.1 * φ j z.2) :=
      ((hm j).comp measurable_fst).mul ((hm j).comp measurable_snd)
    rw [prod_withDensity (hm j) (hm j),
      lintegral_withDensity_eq_lintegral_mul _ hφ measurable_sqdist]
    have hprod : ∫⁻ p : T × T, φ j p.1 * φ j p.2 ∂(μ.prod ν) = A j * B j :=
      lintegral_prod_mul (hm j).aemeasurable (hm j).aemeasurable
    rw [← hprod, ← lintegral_const_mul _ hφ]
    refine lintegral_mono fun p => ?_
    simp only [Pi.mul_apply]
    by_cases h₁ : φ j p.1 = 0
    · simp [h₁]
    by_cases h₂ : φ j p.2 = 0
    · simp [h₂]
    rw [mul_comm]
    exact mul_le_mul_left (pow_le_pow_left' (hd j _ _ h₁ h₂) 2) _
  have sq_a : ∫⁻ x, edist x o ^ 2 ∂a ≤ R ^ 2 * τ := by
    calc ∫⁻ x, edist x o ^ 2 ∂a ≤ ∫⁻ _, R ^ 2 ∂a :=
          lintegral_mono_ae (by
            have := (rest_le hm hs μ c).absolutelyContinuous.ae_le hμ
            filter_upwards [this] with x hx
            exact pow_le_pow_left' hx 2)
      _ = R ^ 2 * t := by rw [lintegral_const]
      _ ≤ _ := mul_le_mul_right hττ _
  have hset : MeasurableSet {y : T | R < edist y o} :=
    measurableSet_lt measurable_const (measurable_id.edist measurable_const)
  have sq_b : ∫⁻ y, edist y o ^ 2 ∂b ≤
      (∫⁻ y in {y | R < edist y o}, edist y o ^ 2 ∂ν) + R ^ 2 * τ := by
    rw [← lintegral_add_compl _ hset]
    refine add_le_add (lintegral_mono' (Measure.restrict_mono_measure (rest_le hm hs ν d) _) le_rfl) ?_
    calc ∫⁻ y in {y | R < edist y o}ᶜ, edist y o ^ 2 ∂b ≤ ∫⁻ _ in {y | R < edist y o}ᶜ, R ^ 2 ∂b :=
          setLIntegral_mono measurable_const fun y hy =>
            pow_le_pow_left' (not_lt.mp (show ¬ R < edist y o from hy)) 2
      _ ≤ ∫⁻ _, R ^ 2 ∂b := setLIntegral_le_lintegral _ _
      _ = R ^ 2 * t := by rw [lintegral_const, hab]
      _ ≤ _ := mul_le_mul_right hττ _
  have far : t⁻¹ * ∫⁻ p, edist p.1 p.2 ^ 2 ∂(a.prod b) ≤
      2 * (∫⁻ x, edist x o ^ 2 ∂a) + 2 * ∫⁻ y, edist y o ^ 2 ∂b := by
    by_cases h : t = 0
    · rw [za h]; simp
    have hsq : Measurable (fun x : T => edist x o ^ 2) := (measurable_id.edist measurable_const).pow_const 2
    calc t⁻¹ * ∫⁻ p, edist p.1 p.2 ^ 2 ∂(a.prod b)
        ≤ t⁻¹ * ∫⁻ p, (2 * edist p.1 o ^ 2 + 2 * edist p.2 o ^ 2) ∂(a.prod b) :=
          mul_le_mul_right (lintegral_mono fun p => edist_sq_le _ _ o) _
      _ = t⁻¹ * (t * (2 * (∫⁻ x, edist x o ^ 2 ∂a) + 2 * ∫⁻ y, edist y o ^ 2 ∂b)) := by
          congr 1
          have hq₁ : Measurable (fun p : T × T => edist p.1 o ^ 2) := hsq.comp measurable_fst
          have hq₂ : Measurable (fun p : T × T => edist p.2 o ^ 2) := hsq.comp measurable_snd
          rw [lintegral_add_left (hq₁.const_mul 2), lintegral_const_mul _ hq₁, lintegral_const_mul _ hq₂]
          have h₁ : ∫⁻ p : T × T, edist p.1 o ^ 2 ∂(a.prod b) = (∫⁻ x, edist x o ^ 2 ∂a) * t := by
            have := lintegral_prod_mul (μ := a) (ν := b) hsq.aemeasurable
              (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable
            simpa [← hab] using this
          have h₂ : ∫⁻ p : T × T, edist p.2 o ^ 2 ∂(a.prod b) = t * (∫⁻ y, edist y o ^ 2 ∂b) := by
            have := lintegral_prod_mul (μ := a) (ν := b)
              (measurable_const (a := (1 : ℝ≥0∞))).aemeasurable hsq.aemeasurable
            simpa [← ht] using this
          rw [h₁, h₂]; ring
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel h htt, one_mul]
  calc W2sq μ ν ≤ ∫⁻ p, edist p.1 p.2 ^ 2 ∂π := W2sq_le hπ
    _ = ∑ j, e j * ∫⁻ p, edist p.1 p.2 ^ 2 ∂((μ.withDensity (φ j)).prod (ν.withDensity (φ j))) +
          t⁻¹ * ∫⁻ p, edist p.1 p.2 ^ 2 ∂(a.prod b) := by
        rw [lintegral_add_measure, lintegral_finsetSum_measure, lintegral_smul_measure]
        simp_rw [lintegral_smul_measure, smul_eq_mul]
    _ ≤ ε ^ 2 + (2 * (R ^ 2 * τ) +
          2 * ((∫⁻ y in {y | R < edist y o}, edist y o ^ 2 ∂ν) + R ^ 2 * τ)) := by
        refine add_le_add ?_ (far.trans (add_le_add (mul_le_mul_right sq_a _) (mul_le_mul_right sq_b _)))
        calc _ ≤ ∑ j, ε ^ 2 * m j := by
              refine Finset.sum_le_sum fun j _ => ?_
              refine (mul_le_mul_right (cell j) _).trans (le_of_eq ?_)
              rw [← dB, ← eA]; ring
          _ = ε ^ 2 * ∑ j, m j := (Finset.mul_sum _ _ _).symm
          _ ≤ ε ^ 2 * 1 := by
              refine mul_le_mul_right ?_ _
              rw [← ha]; exact le_self_add
          _ = _ := mul_one _
    _ = _ := by ring

end Projection.Law
#print axioms Projection.Law.rest_add
#print axioms Projection.Law.soft_coupling
