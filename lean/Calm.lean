import Room
import Failure
import Bands.Stable
/-! Theorem 1, restricted fitting, for procedures that are stable to noise. Failure below the threshold follows from the
confinement of their labelled outputs, which is stated here as the hypothesis `Confinement`. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Input inputs Schedule Delayed Growing)
open Access.Exposure
variable {r : ℕ} (Δ : Simplex r)

/-- The labelled rows are within `ε` of the law of a labelled output, for all bounded Lipschitz tests. The test may
depend on the label in any way. -/
def Confined (u ε : ℝ) {n : ℕ} (l : Fin n → Fin (r + 1)) (Y : Matrix (Fin n) (Fin r) ℝ) : Prop :=
  ∃ (J : ℕ) (S : ℕ → Mt r) (D : Input r J → Fin r → ℝ), Schedule J S ∧ Delayed J S 1 D ∧
    ∀ f : Fin (r + 1) → Ev r → ℝ, (∀ i, LipschitzWith 1 (f i)) → (∀ i y, |f i y| ≤ 1) →
      |(n:ℝ)⁻¹ * ∑ a, f (l a) (toLp 2 (Y a)) - ∫ p, f (tint p.1) (yield u D p) ∂(inputs J S)| ≤ ε

/-- **Confinement of stable procedures**: the first statement of the lemma on finite labels, for the first restriction. Let
`d / n → u²`, let the labels be uniform and independent of the data, and let a sequence of procedures be stable to noise.
Then the joint empirical law of labels and projected rows approaches the set of laws of labelled outputs, in the bounded
Lipschitz metric and in probability. This is a hypothesis: it is not proved here. -/
def Confinement (r : ℕ) : Prop := ∀ u : ℝ, 0 < u → ∀ n d : ℕ → ℕ, Growing n d u →
  ∀ (Ω : ℕ → Type) (_ : ∀ k, MeasurableSpace (Ω k)) (μ : ∀ k, Measure (Ω k)) (_ : ∀ k, IsProbabilityMeasure (μ k))
    (Q : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ) (ℓ : ∀ k, Ω k → Fin (n k) → Fin (r + 1)),
    (∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) → (∀ k ω X, (Q k ω X)ᵀ * Q k ω X = 1) →
    (∀ k, Measurable (ℓ k)) → (∀ k, (μ k).map (ℓ k) = Measure.pi fun _ => die r) → Band.Stable μ Q →
    ∀ ε : ℝ, 0 < ε → Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k)))) {x | ¬ Confined u ε (ℓ k x.1) (x.2 * Q k x.1 x.2)}) atTop (𝓝 0)

/-- Rows that are confined closely enough are not close to the cones. -/
theorem confined_floor (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu : 0 < u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ {n d : ℕ} (l : Fin n → Fin (r + 1)) (X : Matrix (Fin n) (Fin d) ℝ) (U : Matrix (Fin d) (Fin r) ℝ), Confined u ε l (X * U) → ε < shortfall Δ t l X U := by
  obtain ⟨ε, hε, h⟩ := region_floor Δ hr Z hu hd
  refine ⟨ε / 2, by positivity, fun {n d} l X U hc => ?_⟩
  obtain ⟨J, S, D, hS, hD, hf⟩ := hc
  have h1 := h J S D hS hD
  let f (i : Fin (r + 1)) (y : Ev r) : ℝ := min 1 ‖Δ.push t i y‖
  have hf0 (i : Fin (r + 1)) (y : Ev r) : 0 ≤ f i y := le_min zero_le_one (norm_nonneg _)
  have h2 := hf f (fun i => ?_) fun i y => by rw [abs_of_nonneg (hf0 i y)]; exact min_le_left _ _
  · have h3 : (n:ℝ)⁻¹ * ∑ a, f (l a) (toLp 2 ((X * U) a)) ≤ shortfall Δ t l X U := by
      rw [shortfall_eq]
      rcases Nat.eq_zero_or_pos n with hn | hn
      · subst hn; simp
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      refine Real.le_sqrt_of_sq_le ?_
      rw [meanGap, mul_pow, sq (n:ℝ)⁻¹, mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [inv_mul_le_iff₀ hn']
      refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
      rw [Finset.card_univ, Fintype.card_fin]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => pow_le_pow_left₀ (hf0 _ _) (min_le_right _ _) 2) hn'.le
    have h4 := (abs_le.1 h2).1
    linarith
  · refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [NNReal.coe_one, one_mul, Real.dist_eq, dist_eq_norm]
    refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
    rw [sub_self, abs_zero]
    exact max_le (norm_nonneg _) ((abs_norm_sub_norm_le _ _).trans (Δ.push_lip x y))

/-- **Theorem 1, restricted fitting, failure, for stable procedures.** Let `d / n → u²` with `u²` below the restricted
threshold. There is one level `ε > 0` such that every sequence of procedures that is stable to noise has a loss above
`ε` with probability tending to one. This assumes the confinement of stable procedures. -/
theorem stable_miss (hC : Confinement r) (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ {n d : ℕ → ℕ}, Growing n d u →
      ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
        (Q : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ) (ℓ : ∀ k, Ω k → Fin (n k) → Fin (r + 1)),
        (∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) → (∀ k ω X, (Q k ω X)ᵀ * Q k ω X = 1) →
        (∀ k, Measurable (ℓ k)) → (∀ k, (μ k).map (ℓ k) = Measure.pi fun _ => die r) → Band.Stable μ Q →
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k)))) {x | shortfall Δ t (ℓ k x.1) x.2 (Q k x.1 x.2) ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hc⟩ := confined_floor Δ hr Z hu h
  refine ⟨ε, hε, fun {n d} hg Ω _ μ _ Q ℓ hQ hU hℓ hlaw hs => ?_⟩
  have h1 := hC u hu n d hg Ω inferInstance μ inferInstance Q ℓ hQ hU hℓ hlaw hs ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) fun k => measure_mono fun x hx hcon => ?_
  exact absurd hx (not_le.2 (hc _ _ _ hcon))
end Multi
#print axioms Multi.stable_miss
