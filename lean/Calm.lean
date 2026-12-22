import Planted
import Bands.Stable
/-! Theorem 1, restricted fitting, for procedures that are stable to noise: failure below the threshold. The rule with a seed
is reduced to a rule without one, as in `Access.stable_confined`. -/
open MeasureTheory ProbabilityTheory Filter WithLp Matrix
open scoped Topology ENNReal Matrix.Norms.Frobenius
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Growing)
open Access.Exposure (gmat)
open Access.Grove (defect)
variable {r : ℕ} (Δ : Simplex r)

section Jolt
variable {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {n d : ℕ → ℕ} {Q : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ}

theorem jolt_sq (ρ : ℝ) (k : ℕ) (x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ × Matrix (Fin (n k)) (Fin (d k)) ℝ) :
    Band.jolt Q ρ k x ^ 2 = ∑ i, ∑ j, (Q k x.1 x.2.1 i j - Q k x.1 (ρ • x.2.1 + √(1 - ρ ^ 2) • x.2.2) i j) ^ 2 := Band.norm_sq _

theorem jolt_meas (hQ : ∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) (ρ : ℝ) (k : ℕ) :
    Measurable fun x => ENNReal.ofReal (Band.jolt Q ρ k x ^ 2) := by
  have h1 : Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2.1 :=
    (hQ k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have h2 : Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 (Band.blur ρ x.2.1 x.2.2) :=
    (hQ k).comp (measurable_fst.prodMk ((Band.measurable_blur ρ).comp measurable_snd))
  have h3 : ∀ x, Band.jolt Q ρ k x ^ 2 = ∑ i, ∑ j, (Q k x.1 x.2.1 i j - Q k x.1 (Band.blur ρ x.2.1 x.2.2) i j) ^ 2 := fun x => Band.norm_sq _
  simp_rw [h3]
  refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => Measurable.pow_const (Measurable.sub ?_ ?_) 2)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h1)
  · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h2)

theorem defect_eq (ρ : ℝ) (k : ℕ) (ω : Ω k) : defect (Q k ω) ρ =
    ∫⁻ X, ∫⁻ Y, ENNReal.ofReal (Band.jolt Q ρ k (ω, (X, Y)) ^ 2) ∂(gmat (Fin (n k)) (Fin (d k))) ∂(gmat (Fin (n k)) (Fin (d k))) := by
  simp only [jolt_sq]
  rfl

theorem defect_meas (hQ : ∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) (ρ : ℝ) (k : ℕ) :
    Measurable fun ω => defect (Q k ω) ρ := by
  simp only [defect_eq]
  have h1 : Measurable fun p : (Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ) × Matrix (Fin (n k)) (Fin (d k)) ℝ =>
      ENNReal.ofReal (Band.jolt Q ρ k (p.1.1, (p.1.2, p.2)) ^ 2) :=
    (jolt_meas hQ ρ k).comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  exact (h1.lintegral_prod_right' (ν := gmat (Fin (n k)) (Fin (d k)))).lintegral_prod_right' (ν := gmat (Fin (n k)) (Fin (d k)))

/-- The mean square change of a procedure under noise, one seed at a time. -/
theorem jolt_mean (hQ : ∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) (μ : ∀ k, Measure (Ω k)) (ρ : ℝ) (k : ℕ) :
    ∫⁻ ω, defect (Q k ω) ρ ∂(μ k) = ∫⁻ x, ENNReal.ofReal (Band.jolt Q ρ k x ^ 2) ∂(Band.trial μ n d k) := by
  have h1 := jolt_meas hQ ρ k
  rw [Band.trial, lintegral_prod _ h1.aemeasurable]
  refine lintegral_congr fun ω => ?_
  have h2 : Measurable fun y : Matrix (Fin (n k)) (Fin (d k)) ℝ × Matrix (Fin (n k)) (Fin (d k)) ℝ => ENNReal.ofReal (Band.jolt Q ρ k (ω, y) ^ 2) :=
    h1.comp measurable_prodMk_left
  rw [defect_eq]
  exact (lintegral_prod _ h2.aemeasurable).symm
end Jolt

/-- The shares of independent labels. -/
theorem share_small {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)} {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    {ℓ : ∀ k, Ω k → Fin (n k) → Fin (r + 1)} (hℓ : ∀ k, Measurable (ℓ k)) (hlaw : ∀ k, (μ k).map (ℓ k) = Measure.pi fun _ => die r) {κ : ℝ} (hκ : 0 < κ) :
    Tendsto (fun k => μ k {ω | ∃ a, κ < |share (ℓ k ω) a - ((r:ℝ) + 1)⁻¹|}) atTop (𝓝 0) := by
  refine ((share_prob (r := r) hκ).comp hn).congr fun k => ?_
  change (Measure.pi fun _ : Fin (n k) => die r) _ = _
  rw [← hlaw k, Measure.map_apply (hℓ k) (Set.toFinite _).measurableSet]
  rfl

/-- The loss of a procedure is measurable. -/
theorem gap_meas {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} (t : ℝ) {ℓ : Ω → Fin n → Fin (r + 1)} (hℓ : Measurable ℓ)
    {Q : Ω → Matrix (Fin n) (Fin d) ℝ → Matrix (Fin d) (Fin r) ℝ} (hQ : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => Q x.1 x.2) :
    Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => meanGap Δ t (ℓ x.1) (x.2 * Q x.1 x.2) := by
  have h1 : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => (x.2 * Q x.1 x.2 : Matrix (Fin n) (Fin r) ℝ) := by
    refine measurable_pi_iff.2 fun i => measurable_pi_iff.2 fun c => ?_
    change Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => ∑ j, x.2 i j * Q x.1 x.2 j c
    refine Finset.measurable_sum _ fun j _ => Measurable.mul ?_ ?_
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
    · exact (measurable_pi_apply c).comp ((measurable_pi_apply j).comp hQ)
  have h2 : Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => (ℓ x.1, x.2 * Q x.1 x.2) := (hℓ.comp measurable_fst).prodMk h1
  have h3 (f : (Fin n → Fin (r + 1)) → Matrix (Fin n) (Fin r) ℝ → ℝ) (hf : Measurable fun p : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ => f p.1 p.2) :
      Measurable fun x : Ω × Matrix (Fin n) (Fin d) ℝ => f (ℓ x.1) (x.2 * Q x.1 x.2) := hf.comp h2
  exact h3 (meanGap Δ t) (meanGap_meas Δ t)

/-- An event that is rare for all seeds outside two rare sets is rare. -/
theorem seed_rare {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M] (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure M) [IsProbabilityMeasure ν]
    {G : Set (Ω × M)} (hG : MeasurableSet G) {A B : Set Ω} (hA : MeasurableSet A) (hB : MeasurableSet B) {a : ℝ≥0∞} (h1 : μ A ≤ a) (h2 : μ B ≤ a)
    (h3 : ∀ ω, ω ∉ A → ω ∉ B → ν (Prod.mk ω ⁻¹' G) ≤ a) : (μ.prod ν) G ≤ a + a + a := by
  rw [Measure.prod_apply hG]
  calc ∫⁻ ω, ν (Prod.mk ω ⁻¹' G) ∂μ ≤ ∫⁻ ω, (A.indicator 1 ω + B.indicator 1 ω + a) ∂μ := by
        refine lintegral_mono fun ω => ?_
        by_cases hω : ω ∈ A
        · rw [Set.indicator_of_mem hω, add_assoc]
          exact le_add_right prob_le_one
        by_cases hω' : ω ∈ B
        · rw [Set.indicator_of_mem hω']
          exact le_add_right (le_add_left prob_le_one)
        · exact (h3 ω hω hω').trans le_add_self
    _ = μ A + μ B + a := by
        rw [lintegral_add_right _ measurable_const, lintegral_add_right _ (measurable_one.indicator hB), lintegral_indicator_one hA, lintegral_indicator_one hB,
          lintegral_const, measure_univ, mul_one]
    _ ≤ a + a + a := add_le_add (add_le_add h1 h2) le_rfl

set_option maxHeartbeats 1000000 in
/-- **Theorem 1, restricted fitting, failure, for stable procedures.** Let `d / n → u²` with `u²` below the restricted
threshold. There is one level `ε > 0` such that every sequence of procedures that is stable to noise has a loss above
`ε` with probability tending to one. -/
theorem stable_miss (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ {n d : ℕ → ℕ}, Growing n d u →
      ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
        (Q : ∀ k, Ω k → Matrix (Fin (n k)) (Fin (d k)) ℝ → Matrix (Fin (d k)) (Fin r) ℝ) (ℓ : ∀ k, Ω k → Fin (n k) → Fin (r + 1)),
        (∀ k, Measurable fun x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ => Q k x.1 x.2) → (∀ k ω X, (Q k ω X)ᵀ * Q k ω X = 1) →
        (∀ k, Measurable (ℓ k)) → (∀ k, (μ k).map (ℓ k) = Measure.pi fun _ => die r) → Band.Stable μ Q →
        Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k)))) {x | shortfall Δ t (ℓ k x.1) x.2 (Q k x.1 x.2) ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, core⟩ := planted Δ hr Z hu h
  refine ⟨√ε, Real.sqrt_pos.2 hε, fun {n d} hg Ω _ μ _ Q ℓ hQ hU hℓ hlaw hs => ?_⟩
  have hset (k : ℕ) : {x : Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ | shortfall Δ t (ℓ k x.1) x.2 (Q k x.1 x.2) ≤ √ε} =
      {x | meanGap Δ t (ℓ k x.1) (x.2 * Q k x.1 x.2) ≤ ε} := by
    ext x
    change shortfall Δ t (ℓ k x.1) x.2 (Q k x.1 x.2) ≤ √ε ↔ meanGap Δ t (ℓ k x.1) (x.2 * Q k x.1 x.2) ≤ ε
    rw [shortfall_eq, Real.sqrt_le_sqrt_iff hε.le]
  simp only [hset]
  refine Access.tendsto_of_small fun δ hδ => ?_
  have hδ3 : 0 < δ / 3 := by positivity
  obtain ⟨η, η0, core⟩ := core (δ / 3) hδ3
  -- a correlation at which the mean square change is small in all large dimensions
  obtain ⟨ρ, ρ0, ρ1, hρ⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ k in atTop, ∫⁻ ω, defect (Q k ω) ρ ∂(μ k) ≤ ENNReal.ofReal (η * (δ / 3)) := by
    have h1 := hs.eventually_lt_const (ENNReal.ofReal_pos.2 (mul_pos η0 hδ3))
    have h2 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ρ ∈ Set.Ioo (0 : ℝ) 1 := Ioo_mem_nhdsLT one_pos
    obtain ⟨ρ, h3, h4⟩ := (h1.and h2).exists
    exact ⟨ρ, h4.1, h4.2, (eventually_lt_of_limsup_lt h3).mono fun k hk => (jolt_mean hQ μ ρ k).trans_le hk.le⟩
  obtain ⟨τ, τ0, core⟩ := core ρ ρ0 ρ1
  have qm : ∀ k ω, Measurable (Q k ω) := fun k ω => (hQ k).comp measurable_prodMk_left
  let bad (k : ℕ) (ω : Ω k) : Prop := (∀ l, |share (ℓ k ω) l - ((r:ℝ) + 1)⁻¹| ≤ τ) ∧ defect (Q k ω) ρ ≤ ENNReal.ofReal η ∧
    ENNReal.ofReal (δ / 3) ≤ gmat (Fin (n k)) (Fin (d k)) {X | meanGap Δ t (ℓ k ω) (X * Q k ω X) ≤ ε}
  -- the bound is uniform over the seeds with a small change and nearly equal shares
  have uniform : ∀ᶠ k in atTop, ∀ ω, ¬ bad k ω := by
    by_contra hcon
    have h1 : ∃ᶠ k in atTop, ∃ ω, bad k ω := fun h2 => hcon (h2.mono fun k hk ω hω => hk ⟨ω, hω⟩)
    have ne (k : ℕ) : Nonempty (Ω k) := nonempty_of_isProbabilityMeasure (μ k)
    have h2 (k : ℕ) : ∃ ω, (∃ ω', bad k ω') → bad k ω := by
      by_cases hk : ∃ ω, bad k ω
      · exact ⟨hk.choose, fun _ => hk.choose_spec⟩
      · exact ⟨(ne k).some, fun h => absurd h hk⟩
    choose s hs using h2
    refine core n d hg (fun k => Q k (s k)) (fun k => ℓ k (s k)) (h1.mono fun k hk => ?_)
    obtain ⟨h3, h4, h5⟩ := hs k hk
    exact ⟨h3, ⟨qm k _, hU k _, h4⟩, h5⟩
  have hnk : Tendsto n atTop atTop := tendsto_natCast_atTop_iff.1 (Band.growing_points hg hu)
  filter_upwards [hρ, uniform, (share_small hnk hℓ hlaw τ0).eventually_le_const (ENNReal.ofReal_pos.2 hδ3)] with k hk hu' hsh
  have dm := defect_meas hQ ρ k
  have rare : μ k {ω | ENNReal.ofReal η ≤ defect (Q k ω) ρ} ≤ ENNReal.ofReal (δ / 3) := by
    refine (meas_ge_le_lintegral_div dm.aemeasurable (ENNReal.ofReal_pos.2 η0).ne' ENNReal.ofReal_ne_top).trans ?_
    refine (ENNReal.div_le_div_right hk _).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_div_of_pos η0, mul_div_cancel_left₀ _ η0.ne']
  -- integrate over the seed
  have m1 : MeasurableSet {ω | ENNReal.ofReal η ≤ defect (Q k ω) ρ} := measurableSet_le measurable_const dm
  have m2 : MeasurableSet {ω | ∃ a, τ < |share (ℓ k ω) a - ((r:ℝ) + 1)⁻¹|} :=
    hℓ k (Set.toFinite {l : Fin (n k) → Fin (r + 1) | ∃ a, τ < |share l a - ((r:ℝ) + 1)⁻¹|}).measurableSet
  refine (seed_rare (μ k) (gmat (Fin (n k)) (Fin (d k))) (measurableSet_le (gap_meas Δ t (hℓ k) (hQ k)) measurable_const) m1 m2 rare hsh fun ω h1 h2 => ?_).trans_eq ?_
  · by_contra h3
    exact hu' ω ⟨fun l => not_lt.1 fun h4 => h2 ⟨l, h4⟩, (not_le.1 h1).le, (not_le.1 h3).le⟩
  · rw [← ENNReal.ofReal_add hδ3.le hδ3.le, ← ENNReal.ofReal_add (by positivity) hδ3.le]
    congr 1; ring
end Multi
#print axioms Multi.stable_miss
