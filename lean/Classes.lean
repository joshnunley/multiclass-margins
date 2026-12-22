import Reduce
import Calm
import Named
/-! Theorem 1, restricted fitting, for the two classes of the paper: procedures that are stable to noise and procedures that
ask few scalar questions. -/
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology ENNReal Matrix.Norms.Frobenius
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Procedure Growing)
open Access.Exposure
variable {r : ℕ} (Δ : Simplex r)

/-- Logarithmically many rounds ask few scalar questions compared with the number of entries. -/
theorem few_questions {n d : ℕ → ℕ} {u : ℝ} (hg : Growing n d u) (hu : 0 < u) {K : ℝ} (hK : 0 < K) {m : ℕ → ℕ}
    (hm : ∀ k, (m k : ℝ) ≤ K * (Real.log (n k) + 1)) :
    Tendsto (fun k => ((m k * (n k * r + d k * r) : ℕ) : ℝ) / (n k * d k)) atTop (𝓝 0) := by
  have hn := Band.growing_points hg hu
  have hn0 (k : ℕ) : (0:ℝ) < n k := by exact_mod_cast hg.pos k
  have h1 : Tendsto (fun k => (Real.log (n k) + 1) / (n k : ℝ)) atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) := by simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have h3 := (h2.comp hn).add (hn.const_div_atTop 1)
    rw [add_zero] at h3
    exact h3.congr fun k => (add_div _ _ _).symm
  have hq := (Band.growing_quot hg).inv₀ (by positivity)
  have h4 := ((h1.const_mul (K * r)).add ((h1.mul hq).const_mul (K * r)))
  rw [zero_mul, mul_zero, add_zero] at h4
  refine squeeze_zero' (Eventually.of_forall fun k => by positivity) ?_ h4
  filter_upwards [hg.large.eventually_gt_atTop 0] with k hd
  have hd0 : (0:ℝ) < d k := by exact_mod_cast hd
  have hnk := hn0 k
  have e : ((m k * (n k * r + d k * r) : ℕ) : ℝ) / (n k * d k) = m k * (r / n k + r / d k) := by
    push_cast; field_simp; ring
  rw [e]
  refine (mul_le_mul_of_nonneg_right (hm k) (by positivity)).trans (le_of_eq ?_)
  field_simp

/-- **Theorem 1, restricted fitting, success.** Let `d / n → u²` with `u²` above the restricted threshold. One sequence of
deterministic procedures uses `O(log n)` rounds of products with `r` columns, fits margin `t` on every row with probability
tending to one, is stable to noise, and asks `o(n d)` scalar questions. So it is in both classes. -/
theorem both_classes (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t < u ^ 2) {n d : ℕ → ℕ} (hg : Growing n d u) (hd : ∀ k, r ≤ d k) :
    ∃ (K : ℝ) (m : ℕ → ℕ) (P : ∀ k, Procedure (Fin (n k) → Fin (r + 1)) (n k) (d k) r r) (S : ∀ k, Survey (Fin (n k) → Fin (r + 1)) (n k) (d k) r) (N : ℕ → ℕ),
      0 < K ∧ (∀ k, (m k : ℝ) ≤ K * (Real.log (n k) + 1)) ∧
      Tendsto (fun k => dataLaw r (n k) (d k) {p | fitsBy Δ t p ((P k).output (m k) p.1 p.2)}) atTop (𝓝 1) ∧
      (Band.Stable (fun k => Measure.pi fun _ : Fin (n k) => die r) fun k l X => (P k).output (m k) l X) ∧
      Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0) ∧ ∀ k l X, (S k).output (N k) l X = (P k).output (m k) l X := by
  obtain ⟨K, m, P, hK, hm, h1, h2⟩ := products_meet Δ hr Z hu h hg hd
  choose S hS using fun k => survey_exists (P k) (m k)
  exact ⟨K, m, P, S, fun k => m k * (n k * r + d k * r), hK, hm, h1, h2, few_questions hg hu hK hm, hS⟩

/-- **Theorem 1, restricted fitting, failure.** Below the restricted threshold every sequence in either class keeps its loss
above a fixed level. The two hypotheses are the confinement lemma for stable procedures and the theorem of Zhang and Sun. -/
theorem either_class (hC : Confinement r) (hZS : Simulation) (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ {n d : ℕ → ℕ}, Growing n d u →
      ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
        (Q : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ) (ℓ : ∀ k, Ω k → Fin (n k) → Fin (r + 1)),
        (∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) → (∀ k ω X, (Q k ω X)ᵀ * Q k ω X = 1) →
        (∀ k, Measurable (ℓ k)) → (∀ k, (μ k).map (ℓ k) = Measure.pi fun _ => die r) →
        (Band.Stable μ Q ∨ ∃ (N : ℕ → ℕ) (S : ∀ k, Survey (Ω k) (n k) (d k) r), Tendsto (fun k => (N k : ℝ) / (n k * d k)) atTop (𝓝 0) ∧
          ∀ k ω X, (S k).output (N k) ω X = Q k ω X) →
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k)))) {x | shortfall Δ t (ℓ k x.1) x.2 (Q k x.1 x.2) ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨a, ha, h1⟩ := stable_miss Δ hC hr Z hu h
  obtain ⟨b, hb, h2⟩ := surveys_miss Δ hZS hr Z hu h
  refine ⟨min a b, lt_min ha hb, fun {n d} hg Ω _ μ _ Q ℓ hQ hU hℓ hlaw hs => ?_⟩
  rcases hs with hs | ⟨N, S, hN, hs⟩
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h1 hg Ω μ Q ℓ hQ hU hℓ hlaw hs) (fun _ => bot_le)
      fun k => measure_mono fun x (hx : _ ≤ _) => (hx.trans (min_le_left a b) : _ ≤ _)
  · have h3 := h2 hg hN Ω μ S ℓ hℓ hlaw
    simp only [hs] at h3
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ => bot_le)
      fun k => measure_mono fun x (hx : _ ≤ _) => (hx.trans (min_le_right a b) : _ ≤ _)
end Multi
#print axioms Multi.both_classes
#print axioms Multi.either_class
