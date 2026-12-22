import Pursuit.Swing
/-! **The change of the mean log normalizer along a general exchange.** -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
namespace Swing
variable {ι : Type} [Fintype ι] {k : ℕ} {Y : Type} [MeasurableSpace Y] {U : Type} [MeasurableSpace U]
  {κ : Type} [Fintype κ] [MeasurableSpace κ] [MeasurableSingletonClass κ] (R : Swing ι k Y U κ)
  {s : Fin k → ℝ} (c : Bush (gauss ι) k s) {σ : Measure Y} [IsProbabilityMeasure σ] {ρ : Measure U} [IsProbabilityMeasure ρ]

theorem press_int (hs : ∀ i, 0 < s i) (θ : ℝ) : Integrable (c.press ρ (R.full θ)) ((σ.prod (gauss ι)).prod c.μ) :=
  (c.press_mean (ρ := ρ) (mass1_light (R.rate_nonneg R.L0)) hs (R.full_load θ) (Rung.root_mass (σ := σ) (ι := ι) (R.e + |R.b| + R.L) (R.rate R.L))).1

/-- Bounds for the terms. -/
def cap : ℝ := Fintype.card κ * (Fintype.card κ * (R.L * (2 * R.v) * R.L))

/-- Bounds for the terms of one state. -/
def cap' : ℝ := Fintype.card κ * (Fintype.card κ * (2 * R.v * R.L)) + 2 * R.L + R.cap

theorem jump_le (d : ℕ) (u u' : U) (α β : κ) : |R.jump d u u' α β| ≤ 2 * R.v := by
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (meet_le _ _ _ (R.v_le _ _) (R.v_le _ _)) (meet_le _ _ _ (R.v_le _ _) (R.v_le _ _))

theorem duet_le (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) (z z' : c.J × U) : |R.duet c θ ω z z'| ≤ R.cap := by
  obtain ⟨ψ, hW⟩ := c.exists_whole (Measure.dirac ω.1.1)
  rw [← R.blend_pair c hW (ρ := Measure.dirac z.2)]
  exact Blend.pair_le _ θ ω z z'

theorem duet_meas (θ : ℝ) : Measurable fun q : ((Y × (ι → ℝ)) × c.A) × ((c.J × U) × (c.J × U)) => R.duet c θ q.1 q.2.1 q.2.2 := by
  rcases isEmpty_or_nonempty (((Y × (ι → ℝ)) × c.A) × ((c.J × U) × (c.J × U))) with h | ⟨⟨ω, z, z'⟩⟩
  · exact measurable_of_empty _
  · obtain ⟨ψ, hW⟩ := c.exists_whole (Measure.dirac ω.1.1)
    have h := (R.blend c hW (Measure.dirac z.2)).pair_meas θ
    simp only [R.blend_pair c hW] at h
    exact h

theorem solo_meas (θ : ℝ) : Measurable fun q : ((Y × (ι → ℝ)) × c.A) × (c.J × U) => R.solo c θ q.1 q.2 := by
  rcases isEmpty_or_nonempty (((Y × (ι → ℝ)) × c.A) × (c.J × U)) with h | ⟨⟨ω, z⟩⟩
  · exact measurable_of_empty _
  · obtain ⟨ψ, hW⟩ := c.exists_whole (Measure.dirac ω.1.1)
    have h1 := (R.blend c hW (Measure.dirac z.2)).self_meas θ
    have h2 := ((R.blend c hW (Measure.dirac z.2)).pair_meas θ).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_snd) : Measurable fun p : ((Y × (ι → ℝ)) × c.A) × (c.J × U) => (p.1, (p.2, p.2)))
    simp only [Function.comp_def] at h2
    have h := h1.add h2
    simp only [Pi.add_def, R.blend_self c hW] at h
    exact h

theorem solo_le (θ : ℝ) (ω : (Y × (ι → ℝ)) × c.A) (z : c.J × U) : |R.solo c θ ω z| ≤ R.cap' := by
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) (R.duet_le c θ ω z z))
  · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (g := fun _ => ∑ _β : κ, 2 * R.v * R.L) fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)).trans (le_of_eq ?_))
    · rw [abs_mul]
      have h := R.jump_le (c.dist z.1 z.1) z.2 z.2 α β
      exact mul_le_mul h (R.f2_le _ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans h)
    · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (R.w_le _) zero_le_two

/-- The rate of change in the angle, without the factor from the angle. -/
def flow (ρ : Measure U) (σ : Measure Y) (θ : ℝ) : ℝ := R.mean c ρ σ θ 1 (fun ω z => R.solo c θ ω (z 0)) - R.mean c ρ σ θ 2 fun ω z => R.duet c θ ω (z 0) (z 1)

/-- **The change of the mean log normalizer.** -/
theorem rise (hs : ∀ i, 0 < s i) {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) : IntervalIntegrable (fun θ => Real.sin θ * Real.cos θ * R.flow c ρ σ θ) volume θ₁ θ₂ ∧
    R.level c ρ σ θ₂ - R.level c ρ σ θ₁ = ∫ θ in θ₁..θ₂, Real.sin θ * Real.cos θ * R.flow c ρ σ θ := by
  obtain ⟨ψ, hW⟩ := c.exists_whole σ
  have ne := Rung.base_ne c (ρ := ρ)
  have nS : Nonempty (c.J × U) := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne (c.base ρ) (Measure.eq_zero_of_isEmpty _)
  set B := R.blend c hW ρ with hB
  have fr (θ ω) : B.free θ ω = c.press ρ (R.full θ) ω := by
    change Real.log (∫ z, Real.exp (B.E θ ω z) ∂c.base ρ) = _
    rw [hB, R.blend_E c hW]; rfl
  have e (θ : ℝ) : (B.at' θ).av 1 (fun ω s => B.push θ ω s 0) = R.flow c ρ σ θ := by
    have p (ω) (s : Fin 1 → c.J × U) : B.push θ ω s 0 = R.solo c θ ω (s 0) - ∫ σ', R.duet c θ ω (s 0) σ' ∂(B.at' θ).gibbs ω := by
      rw [Blend.push, Fin.sum_univ_one, ← R.blend_self c hW (ρ := ρ), Blend.next]
      simp only [hB, R.blend_pair c hW]
      push_cast; ring
    have pl : Measurable fun p : ((Y × (ι → ℝ)) × c.A) × (Fin 1 → c.J × U) => (p.1, p.2 0) := measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd)
    have m1 : Measurable (Function.uncurry fun (ω) (s : Fin 1 → c.J × U) => R.solo c θ ω (s 0)) := by
      have h := (R.solo_meas c θ).comp pl
      exact h
    have m2 : Measurable (Function.uncurry fun (ω) (s : Fin 1 → c.J × U) => ∫ σ', R.duet c θ ω (s 0) σ' ∂(B.at' θ).gibbs ω) := by
      have h := (B.next_meas θ).comp pl
      simp only [Function.comp_def, Blend.next, hB, R.blend_pair c hW] at h
      exact h
    have b2 (ω) (s : Fin 1 → c.J × U) : |∫ σ', R.duet c θ ω (s 0) σ' ∂(B.at' θ).gibbs ω| ≤ B.cap := by
      have h := B.next_le θ ω (s 0)
      simp only [Blend.next, hB, R.blend_pair c hW] at h
      exact h
    simp only [p]
    rw [(B.at' θ).av_sub m1 (fun ω s => R.solo_le c θ ω (s 0)) m2 b2, (B.at' θ).av_next (n := 1) 0 (g := fun ω z z' => R.duet c θ ω z z') (R.duet_meas c θ) (R.duet_le c θ),
      hB, R.blend_av c hW, R.blend_av c hW]; rfl
  have t := B.free_total h12
  simp only [e, fr] at t
  refine ⟨t.2.1, ?_⟩
  rw [level, level, ← integral_sub (R.press_int c hs θ₂) (R.press_int c hs θ₁), ← t.2.2]
  exact congrArg (fun μ => ∫ ω, c.press ρ (R.full θ₂) ω - c.press ρ (R.full θ₁) ω ∂μ) hW.law.symm
end Swing
end Projection.Gibbs
#print axioms Projection.Gibbs.Swing.rise
