import Sketch
/-! A plan whose rows have a small loss on average gives a procedure whose rows have a small loss
on average. The loss of a row may depend on the seed of the row. -/
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Access
open Exposure
namespace Plan
variable {r m w : ℕ} (p : Plan r m w)

/-- An event of the run of a procedure needs a bad transcript or bad row data. -/
theorem run_prob {n d : ℕ} {E : Set ((Fin n → unitInterval) × Matrix (Fin n) (Fin d) ℝ)} (hE : MeasurableSet E)
    {B : Set (Fin n → Datum ((m + 1) * w))} (hB : MeasurableSet B) {δ : ℝ} {g : ℝ≥0∞}
    (hgood : ∀ ω : Fin n → unitInterval, noise (Fin n) (Fin d) {ξ | ¬Good (p.machine ω) ((m + 1) * w) δ ξ} ≤ g)
    (h : ∀ (ω : Fin n → unitInterval) (ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)) (X : Matrix (Fin n) (Fin d) ℝ),
      Good (p.machine ω) ((m + 1) * w) δ ξ → data ω ξ ∉ B → (ω, fill (sim (p.machine ω) ξ ((m + 1) * w)) X) ∉ E) :
    ((seeds n).prod (gmat (Fin n) (Fin d))) E ≤ g + (Measure.pi fun _ : Fin n => datum ((m + 1) * w)) B := by
  have h1 (ω : Fin n → unitInterval) : gmat (Fin n) (Fin d) (Prod.mk ω ⁻¹' E) ≤ g + noise (Fin n) (Fin d) {ξ | data ω ξ ∈ B} := by
    set q : ℕ → Query (Fin n) (Fin d) := p.machine ω with hq
    have hEω : MeasurableSet (Prod.mk ω ⁻¹' E) := measurable_prodMk_left hE
    have h1 := congrArg (fun μ => μ (Prod.snd ⁻¹' (Prod.mk ω ⁻¹' E))) (run_joint q ((m + 1) * w))
    rw [Measure.map_apply (by fun_prop) (measurable_snd hEω), Measure.map_apply (by fun_prop) (measurable_snd hEω)] at h1
    refine (le_of_eq h1).trans ?_
    calc _ ≤ ((noise (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))) (({ξ | ¬Good q ((m + 1) * w) δ ξ} ∪ {ξ | data ω ξ ∈ B}) ×ˢ Set.univ) := by
          refine measure_mono fun x hx => ⟨?_, Set.mem_univ _⟩
          by_contra hcon
          simp only [Set.mem_union, not_or] at hcon
          exact h ω x.1 x.2 (not_not.1 hcon.1) hcon.2 hx
      _ = noise (Fin n) (Fin d) ({ξ | ¬Good q ((m + 1) * w) δ ξ} ∪ {ξ | data ω ξ ∈ B}) := by rw [Measure.prod_prod, measure_univ, mul_one]
      _ ≤ _ := (measure_union_le _ _).trans (add_le_add (hgood ω) le_rfl)
  rw [Measure.prod_apply hE]
  calc ∫⁻ ω, gmat (Fin n) (Fin d) (Prod.mk ω ⁻¹' E) ∂(seeds n) ≤ ∫⁻ ω, (g + noise (Fin n) (Fin d) {ξ | data ω ξ ∈ B}) ∂(seeds n) := lintegral_mono h1
    _ = g + ((seeds n).prod (noise (Fin n) (Fin d))) ((fun x => (data x.1 x.2 : Fin n → Datum ((m + 1) * w))) ⁻¹' B) := by
        rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one, Measure.prod_apply (measurable_data _ n d hB)]
        rfl
    _ = _ := by rw [← data_law ((m + 1) * w) n d, Measure.map_apply (measurable_data _ n d) hB]

/-- The mean loss of the rows of a procedure. -/
noncomputable def meanLoss (f : unitInterval → (Fin r → ℝ) → ℝ) {n : ℕ} (ω : Fin n → unitInterval) (Y : Matrix (Fin n) (Fin r) ℝ) : ℝ :=
  (n:ℝ)⁻¹ * ∑ a, f (ω a) (Y a)

theorem meanLoss_meas {f : unitInterval → (Fin r → ℝ) → ℝ} (hf : Measurable fun q : unitInterval × (Fin r → ℝ) => f q.1 q.2) (n : ℕ) :
    Measurable fun x : (Fin n → unitInterval) × Matrix (Fin n) (Fin r) ℝ => meanLoss f x.1 x.2 := by
  refine (Finset.measurable_sum _ fun a _ => ?_).const_mul _
  have h1 : Measurable fun x : (Fin n → unitInterval) × Matrix (Fin n) (Fin r) ℝ => (x.1 a, x.2 a) :=
    ((measurable_pi_apply a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
  exact hf.comp h1

/-- **A small loss of the plan gives a small loss of the rows of its procedure.** -/
theorem loss_small (u : ℝ) {f : unitInterval → (Fin r → ℝ) → ℝ} (hf : Measurable fun q : unitInterval × (Fin r → ℝ) => f q.1 q.2)
    (h0 : ∀ s x, 0 ≤ f s x) (h2 : ∀ s x y, f s x ≤ 2 * f s y + 2 * ((x - y) ⬝ᵥ (x - y))) {ε : ℝ} (hε : 0 < ε)
    (hp : ∫⁻ x, ENNReal.ofReal (f x.1 (p.row u x)) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal ε) {η : ℝ} (hη : 0 < η) :
    ∃ κ > 0, ∃ D₀ : ℕ, ∀ n d : ℕ, 0 < n → D₀ ≤ d → |√(d / n : ℝ) - u| ≤ κ → ∀ hr : r ≤ d,
      ((seeds n).prod (gmat (Fin n) (Fin d))) {x | 8 * ε < meanLoss f x.1 (x.2 * (p.procedure n hr).output m x.1 x.2)} ≤ ENNReal.ofReal η := by
  have hfr : Measurable fun x : Datum ((m + 1) * w) => f x.1 (p.row u x) := hf.comp (measurable_fst.prodMk (p.measurable_row u))
  have hfi : Integrable (fun x : Datum ((m + 1) * w) => f x.1 (p.row u x)) (datum ((m + 1) * w)) := by
    refine ⟨hfr.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun x => h0 _ _)]
    exact hp.trans_lt ENNReal.ofReal_lt_top
  have hfm : ∫ x, f x.1 (p.row u x) ∂(datum ((m + 1) * w)) ≤ ε := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall fun x => h0 _ _)] at hp
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).1 hp
  obtain ⟨δ, d0, d1, hout⟩ := p.output_uniform u hε
  obtain ⟨κ₀, k0, D, hgood⟩ := good_event d0 d1 (le_max_left 1 ((|u| + 1) ^ 2))
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 3) := ENNReal.ofReal_pos.2 (by positivity)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (((p.typical_prob u d0).eventually_le_const hη2).and
    ((average_prob (datum ((m + 1) * w)) hfr hfi hε).eventually_le_const hη2))
  have hexp : ∀ᶠ d : ℕ in atTop, Real.exp (-(κ₀ * d)) ≤ η / 3 := by
    have h2 : Tendsto (fun d : ℕ => Real.exp (-(κ₀ * d))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_natCast_atTop_atTop.const_mul_atTop k0)
    exact h2.eventually_le_const (by positivity)
  have hbig : ∀ x : ℝ, ∀ᶠ d : ℕ in atTop, x ≤ d := fun x => tendsto_natCast_atTop_atTop.eventually_ge_atTop x
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (((((eventually_ge_atTop D).and hexp).and
    (hbig (((m + 1) * w : ℕ) / κ₀))).and (hbig δ⁻¹)).and (hbig (max 1 ((|u| + 1) ^ 2) * N)))
  refine ⟨δ, d0, D₀, fun n d hn hd hu hr => ?_⟩
  obtain ⟨⟨⟨⟨hd1, hd2⟩, hd3⟩, hd4⟩, hd5⟩ := hD₀ d hd
  have hN' : N ≤ n := rows_grow hn (hu.trans d1.le) hd5
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let B₁ : Set (Fin n → Datum ((m + 1) * w)) := {x | ¬p.Typical u δ x}
  let B₂ : Set (Fin n → Datum ((m + 1) * w)) := {x | ε ≤ |(n:ℝ)⁻¹ * ∑ a, f (x a).1 (p.row u (x a)) - ∫ y, f y.1 (p.row u y) ∂(datum ((m + 1) * w))|}
  have hB₁ : MeasurableSet B₁ := p.measurableSet_typical u δ hn
  have hB₂ : MeasurableSet B₂ := by
    refine measurableSet_le measurable_const (measurable_abs.comp (((Finset.measurable_sum _ fun a _ => ?_).const_mul _).sub_const _))
    exact hfr.comp (measurable_pi_apply a)
  have hE : MeasurableSet {x : (Fin n → unitInterval) × Matrix (Fin n) (Fin d) ℝ |
      8 * ε < meanLoss f x.1 (x.2 * (p.procedure n hr).output m x.1 x.2)} := by
    refine measurableSet_lt measurable_const ((meanLoss_meas hf n).comp (measurable_fst.prodMk ?_))
    exact measurable_mmul measurable_snd ((p.procedure n hr).measurable_output m measurable_fst measurable_snd)
  have hg (ω : Fin n → unitInterval) : noise (Fin n) (Fin d) {ξ | ¬Good (p.machine ω) ((m + 1) * w) δ ξ} ≤ ENNReal.ofReal (η / 3) := by
    refine (hgood n d _ hd1 (ratio_bound hn d1.le hu) ?_ _).trans (ENNReal.ofReal_le_ofReal hd2)
    rw [div_le_iff₀ k0] at hd3
    linarith
  refine (p.run_prob hE (hB₁.union hB₂) hg fun ω ξ X hG hB hX => ?_).trans ?_
  · simp only [Set.mem_union, not_or] at hB
    have hT : p.Typical u δ (data ω ξ) := not_not.1 hB.1
    have hav : |(n:ℝ)⁻¹ * ∑ a, f (data (K := (m + 1) * w) ω ξ a).1 (p.row u (data ω ξ a)) - ∫ y, f y.1 (p.row u y) ∂(datum ((m + 1) * w))| < ε :=
      not_le.1 fun h => hB.2 h
    obtain ⟨hF, hclose⟩ := hout n d hn hd4 hu ω ξ hG hT
    have h3 : 8 * ε < meanLoss f ω (fill (sim (p.machine ω) ξ ((m + 1) * w)) X *
      (p.procedure n hr).output m ω (fill (sim (p.machine ω) ξ ((m + 1) * w)) X)) := hX
    rw [p.output_known ω ξ hr X, meanLoss] at h3
    simp only [p.image_rows ω ξ X hF] at h3
    have h4 := (abs_lt.1 hav).2
    have h5 : (n:ℝ)⁻¹ * ∑ a, f (ω a) (∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) ≤
        2 * ((n:ℝ)⁻¹ * ∑ a, f (ω a) (p.row u (data ω ξ a))) + 2 * ((n : ℝ)⁻¹ * ∑ a,
          ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) - p.row u (data ω ξ a)) ⬝ᵥ
          ((∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) - p.row u (data ω ξ a))) := by
      have h7 := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
        h2 (ω a) (∑ k ∈ Finset.range ((m + 1) * w), img (p.machine ω) ξ k a • p.c k) (p.row u (data ω ξ a)))
        (show (0:ℝ) ≤ (n:ℝ)⁻¹ by positivity)
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, mul_add] at h7
      linarith
    have h6 : (n:ℝ)⁻¹ * ∑ a, f (ω a) (p.row u (data ω ξ a)) < 2 * ε := by
      have : (n:ℝ)⁻¹ * ∑ a, f (data (K := (m + 1) * w) ω ξ a).1 (p.row u (data ω ξ a)) < 2 * ε := by linarith
      exact this
    linarith
  · obtain ⟨a1, a2⟩ := hN n hN'
    calc _ ≤ ENNReal.ofReal (η / 3) + (ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3)) :=
          add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add a1 a2))
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1; ring
end Plan
end Access
#print axioms Access.Plan.loss_small
