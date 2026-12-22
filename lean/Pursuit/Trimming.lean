import Pursuit.TrimTail
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries
/-! The trimming lemma. If a law of finite second moment can be fitted weakly
in probability over independent Gaussian rows, with the marks held fixed, then
the smallest quadratic transport error tends to zero almost surely. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp
open scoped ENNReal NNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {F Θ : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F]
  [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
  {E : ℕ → Type*} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
  [∀ k, FiniteDimensional ℝ (E k)] [∀ k, MeasurableSpace (E k)] [∀ k, BorelSpace (E k)]

/-- Weak fits exist with probability tending to one: for every weak
neighbourhood of `ν` some allowed projection puts the joint empirical law of
the marks and the scores in it. -/
def WeaklyFitted {n : ℕ → ℕ} (θ : ∀ k, Fin (n k) → Θ) (𝒬 : ∀ k, Set (E k →L[ℝ] F))
    (ν : ProbabilityMeasure (WithLp 2 (Θ × F))) : Prop :=
  ∀ U ∈ 𝓝 ν, Tendsto (fun k => rows (Fin (n k)) (E k) {X | ∃ Q ∈ 𝒬 k, ∃ P ∈ U,
    (P : Measure (WithLp 2 (Θ × F))) = emp (fitted (θ k) Q X)}) atTop (𝓝 1)

variable {n : ℕ → ℕ} {θ : ∀ k, Fin (n k) → Θ} {𝒬 : ∀ k, Set (E k →L[ℝ] F)}
  {ν : ProbabilityMeasure (WithLp 2 (Θ × F))} {ρ : Measure Θ}

theorem refit_lower (hn : ∀ᶠ k in atTop, n k ≠ 0) (hQ : ∀ k, ∀ Q ∈ 𝒬 k, ‖Q‖ ≤ 1)
    (hν : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure (WithLp 2 (Θ × F))) ≠ ⊤) (hρ : ∫⁻ y, edist y 0 ^ 2 ∂ρ ≠ ⊤)
    (hθ : Tendsto (fun k => W2 (emp (θ k)) ρ) atTop (𝓝 0)) (hfit : WeaklyFitted θ 𝒬 ν)
    {δ η : ℝ} (hδ : 0 < δ) (hη : 0 < η) : ∀ᶠ k in atTop, (𝒬 k).Nonempty ∧
      ENNReal.ofReal (Real.exp (-(η * n k)) / 4) ≤
        rows (Fin (n k)) (E k) {X | fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) X ≤ ENNReal.ofReal δ} := by
  set M := ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure (WithLp 2 (Θ × F))) with hM
  set M' := M.toReal with hM'
  have hM0 : 0 ≤ M' := ENNReal.toReal_nonneg
  have hMe : M = ENNReal.ofReal M' := (ENNReal.ofReal_toReal hν).symm
  set r : ℝ := (Module.finrank ℝ F : ℝ) with hr
  have hr0 : 0 ≤ r := Nat.cast_nonneg _
  set s : ℝ := δ ^ 2 with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨R, hR1, hR⟩ := tail_small ρ 0 hρ (ENNReal.ofReal_pos.mpr (show 0 < s / 100 by positivity))
  obtain ⟨ε₀, hε₀, hrate⟩ := exists_rate hη
  have hR2 : 1 ≤ R ^ 2 := by nlinarith
  set D : ℝ := (r + 1) * (M' + 1) * R ^ 2 with hD
  have hD1 : r + 1 ≤ D := by
    have : r + 1 ≤ (r + 1) * (M' + 1) := le_mul_of_one_le_right (by linarith) (by linarith)
    exact this.trans (le_mul_of_one_le_right (by positivity) hR2)
  have hD2 : M' + 1 ≤ D := by
    have : M' + 1 ≤ (r + 1) * (M' + 1) := le_mul_of_one_le_left (by linarith) (by linarith)
    exact this.trans (le_mul_of_one_le_right (by positivity) hR2)
  have hD3 : R ^ 2 ≤ D := le_mul_of_one_le_left (by positivity) (one_le_mul_of_one_le_of_one_le
    (by linarith) (by linarith))
  have hD0 : 0 < D := by linarith
  set ε : ℝ := min ε₀ (min (1 / 2) (s / (100 * D))) with hεd
  have hε : 0 < ε := by positivity
  have hε1 : ε < 1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)
  have hεD : ε * D ≤ s / 100 := by
    have : ε ≤ s / (100 * D) := (min_le_right _ _).trans (min_le_right _ _)
    calc ε * D ≤ s / (100 * D) * D := mul_le_mul_of_nonneg_right this hD0.le
      _ = s / 100 := by field_simp
  have e1 : ε * (r + 1) ≤ s / 100 := (mul_le_mul_of_nonneg_left hD1 hε.le).trans hεD
  have e2 : ε * (M' + 1) ≤ s / 100 := (mul_le_mul_of_nonneg_left hD2 hε.le).trans hεD
  have e3 : ε * R ^ 2 ≤ s / 100 := (mul_le_mul_of_nonneg_left hD3 hε.le).trans hεD
  obtain ⟨U, hU, hnear⟩ := near_fit ν 0 hν hε hε1
  have h₁ := (tendsto_order.mp (hfit U hU)).1 2⁻¹ (by simp)
  have h₂ := (tendsto_order.mp hθ).2 (ENNReal.ofReal (δ / 10)) (ENNReal.ofReal_pos.mpr (by positivity))
  filter_upwards [hn, h₁, h₂] with k hk hk₁ hk₂
  have hne : (𝒬 k).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty] at h
    simp [h] at hk₁
  refine ⟨hne, ?_⟩
  have two : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have hW : W2sq (emp (θ k)) ρ ≤ ENNReal.ofReal (s / 100) := by
    rw [← W2_sq]
    refine (pow_le_pow_left' hk₂.le 2).trans (le_of_eq ?_)
    rw [← ENNReal.ofReal_pow (by positivity)]; congr 1; rw [hs]; ring
  have hmark (S : Finset (Fin (n k))) (hS : (Sᶜ.card : ℝ) ≤ ε * n k) :
      (n k : ℝ≥0∞)⁻¹ * ∑ i ∈ Sᶜ, ‖θ k i‖ₑ ^ 2 ≤ ENNReal.ofReal (6 * s / 100) := by
    have h := mark_energy hk (θ k) ρ 0 (ENNReal.ofReal R) hS
    simp only [edist_zero_right] at h hR
    refine h.trans ?_
    calc _ ≤ 2 * ENNReal.ofReal (s / 100) +
          2 * (ENNReal.ofReal ε * ENNReal.ofReal R ^ 2 + ENNReal.ofReal (s / 100)) := by gcongr
      _ = ENNReal.ofReal (2 * (s / 100) + 2 * (ε * R ^ 2 + s / 100)) := by
          rw [two, ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul hε.le,
            ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  have hmain := refit (E := E k) hk (θ k) hne (hQ k) (ν : Measure (WithLp 2 (Θ × F))) hε hmark
  have hsl : slack F ε (ENNReal.ofReal (6 * s / 100)) M ≤ ENNReal.ofReal δ ^ 2 := by
    rw [slack, hMe, two, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul hε.le,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_pow hδ.le]
    apply ENNReal.ofReal_le_ofReal
    rw [← hs, ← hr]
    nlinarith [mul_nonneg hε.le hr0, mul_nonneg hε.le hM0]
  set G := rows (Fin (n k)) (E k)
    {X | fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) X ≤ ENNReal.ofReal δ} with hG
  have hgood : rows (Fin (n k)) (E k) {X | fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) X ^ 2 ≤
      slack F ε (ENNReal.ofReal (6 * s / 100)) M} ≤ G := by
    refine measure_mono fun X hX => ?_
    exact (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.mp (le_trans hX hsl)
  have hhalf : 2⁻¹ ≤ ENNReal.ofReal (Real.exp (η * n k)) * (2 * G) := by
    refine hk₁.le.trans ((measure_mono fun X hX => ?_).trans (hmain.trans (mul_le_mul' ?_
      (mul_le_mul_right hgood _))))
    · obtain ⟨Q, hQ', P, hPU, hP⟩ := hX
      obtain ⟨S, h⟩ := hnear (n k) _ P hk hP hPU
      exact ⟨Q, hQ', S, h⟩
    · rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hrate ε (min_le_left _ _) (n k))
  have hh : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos]; simp
  calc ENNReal.ofReal (Real.exp (-(η * n k)) / 4)
      = 2⁻¹ * (ENNReal.ofReal (Real.exp (-(η * n k))) * 2⁻¹) := by
        rw [hh, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
    _ ≤ 2⁻¹ * (ENNReal.ofReal (Real.exp (-(η * n k))) * (ENNReal.ofReal (Real.exp (η * n k)) * (2 * G))) := by
        gcongr
    _ = G := by
        rw [← mul_assoc (ENNReal.ofReal _), ← ENNReal.ofReal_mul (by positivity), ← Real.exp_add,
          neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one, one_mul, ← mul_assoc,
          ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- At each tolerance the fitting error exceeds it with exponentially small probability. -/
theorem fit_rate {c : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k)
    (hQ : ∀ k, ∀ Q ∈ 𝒬 k, ‖Q‖ ≤ 1)
    (hν : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure (WithLp 2 (Θ × F))) ≠ ⊤) (hρ : ∫⁻ y, edist y 0 ^ 2 ∂ρ ≠ ⊤)
    (hθ : Tendsto (fun k => W2 (emp (θ k)) ρ) atTop (𝓝 0)) (hfit : WeaklyFitted θ 𝒬 ν)
    {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ k in atTop, rows (Fin (n k)) (E k)
      {X | ENNReal.ofReal (3 * δ) ≤ fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) X} ≤
        ENNReal.ofReal (Real.exp (-(2 / Real.pi ^ 2 * δ ^ 2 * n k))) := by
  set a : ℝ := 2 / Real.pi ^ 2 * δ ^ 2 with ha
  have ha0 : 0 < a := by positivity
  have hn0 : ∀ᶠ k in atTop, n k ≠ 0 := by
    filter_upwards [hn, eventually_ge_atTop 1] with k hk h1 h0
    rw [h0, Nat.cast_zero] at hk
    have : (0:ℝ) < c * k := mul_pos hc (by exact_mod_cast h1)
    linarith
  have hlow := refit_lower hn0 hQ hν hρ hθ hfit hδ (half_pos ha0)
  have hbig : ∀ᶠ k in atTop, 4 < a / 2 * n k := by
    have ht : Tendsto (fun k : ℕ => a / 2 * (c * k)) atTop atTop :=
      ((tendsto_natCast_atTop_atTop.const_mul_atTop hc).const_mul_atTop (half_pos ha0))
    filter_upwards [hn, ht.eventually_gt_atTop 4] with k h1 h2
    exact h2.trans_le (mul_le_mul_of_nonneg_left h1 (half_pos ha0).le)
  filter_upwards [hn0, hlow, hbig] with k hk hl hb
  obtain ⟨hne, hl⟩ := hl
  obtain ⟨e, he⟩ := fit_tails (E := E k) hk (θ k) hne (hQ k) (ν : Measure (WithLp 2 (Θ × F))) hν
  have : Nonempty (Fin (n k)) := ⟨⟨0, Nat.pos_of_ne_zero hk⟩⟩
  have hfin (X : Fin (n k) → E k) : fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) X ≠ ⊤ :=
    fit_ne_top (θ k) hne _ hν X
  have hed : e ≤ 2 * δ := by
    by_contra h
    push Not at h
    have h1 := hl.trans ((measure_mono fun X hX => ?_).trans (he δ hδ.le).2)
    · rw [ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le, div_le_iff₀ (by norm_num)] at h1
      have h2 : Real.exp (-(a / 2 * n k)) = Real.exp (-(a * n k)) * Real.exp (a / 2 * n k) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [h2] at h1
      have h3 := le_of_mul_le_mul_left h1 (Real.exp_pos _)
      linarith [Real.add_one_le_exp (a / 2 * n k)]
    · have : (fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) X).toReal ≤ δ :=
        ENNReal.toReal_le_of_le_ofReal hδ.le hX
      simp only [mem_ofPred_eq]; linarith
  refine (measure_mono fun X hX => ?_).trans (he δ hδ.le).1
  have : 3 * δ ≤ (fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) X).toReal :=
    (ENNReal.ofReal_le_iff_le_toReal (hfin X)).mp hX
  simp only [mem_ofPred_eq]; linarith

/-- **Trimming lemma.** Marks are deterministic with empirical laws converging
in quadratic transport cost to a law of finite second moment. The rows are
independent standard Gaussian vectors for each `k`; nothing is assumed about
their joint law over different `k`. -/
theorem trimming {c : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k)
    (hQ : ∀ k, ∀ Q ∈ 𝒬 k, ‖Q‖ ≤ 1)
    (hν : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure (WithLp 2 (Θ × F))) ≠ ⊤) (hρ : ∫⁻ y, edist y 0 ^ 2 ∂ρ ≠ ⊤)
    (hθ : Tendsto (fun k => W2 (emp (θ k)) ρ) atTop (𝓝 0)) (hfit : WeaklyFitted θ 𝒬 ν)
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ∀ k, Ω → Fin (n k) → E k}
    (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = rows (Fin (n k)) (E k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) (X k ω)) atTop (𝓝 0) := by
  have key (j : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, fit (θ k) (𝒬 k) (ν : Measure (WithLp 2 (Θ × F))) (X k ω) <
      ENNReal.ofReal (3 * ((j:ℝ) + 1)⁻¹) := by
    set δ : ℝ := ((j:ℝ) + 1)⁻¹ with hδ
    have hδ0 : 0 < δ := by positivity
    obtain ⟨K, hK⟩ := eventually_atTop.mp ((fit_rate hc hn hQ hν hρ hθ hfit hδ0).and hn)
    set b : ℝ := 2 / Real.pi ^ 2 * δ ^ 2 * c with hb
    have hb0 : 0 < b := by positivity
    let A (k : ℕ) : Set Ω :=
      X (k + K) ⁻¹' {x | ENNReal.ofReal (3 * δ) ≤ fit (θ (k + K)) (𝒬 (k + K)) (ν : Measure (WithLp 2 (Θ × F))) x}
    have hA (k : ℕ) : μ (A k) ≤ ENNReal.ofReal (Real.exp (-b) ^ k) := by
      obtain ⟨h1, h2⟩ := hK (k + K) (Nat.le_add_left _ _)
      refine (Measure.le_map_apply (hX _) _).trans ?_
      rw [hlaw]
      refine h1.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [← Real.exp_nat_mul]
      apply Real.exp_le_exp.mpr
      have h3 : (0:ℝ) ≤ 2 / Real.pi ^ 2 * δ ^ 2 := by positivity
      have h4 := mul_le_mul_of_nonneg_left h2 h3
      push_cast at h4
      have h5 : 0 ≤ b * K := by positivity
      have h6 : 2 / Real.pi ^ 2 * δ ^ 2 * (c * (k + K)) = b * k + b * K := by rw [hb]; ring
      nlinarith
    have hsum : ∑' k, μ (A k) ≠ ⊤ := by
      refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hA)
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
        (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))]
      exact ENNReal.ofReal_ne_top
    filter_upwards [ae_eventually_notMem hsum] with ω hω
    obtain ⟨N, hN⟩ := eventually_atTop.mp hω
    refine eventually_atTop.mpr ⟨N + K, fun k hk => ?_⟩
    have h := hN (k - K) (by omega)
    have e : k - K + K = k := by omega
    simp only [A, mem_preimage, mem_ofPred_eq, not_le] at h
    rw [e] at h
    exact h
  filter_upwards [ae_all_iff.mpr key] with ω hω
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨j, hj⟩ : ∃ j : ℕ, ENNReal.ofReal (3 * ((j:ℝ) + 1)⁻¹) ≤ ε := by
    have ht : Tendsto (fun j : ℕ => ENNReal.ofReal (3 * ((j:ℝ) + 1)⁻¹)) atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 3
      simpa using ENNReal.tendsto_ofReal h
    exact ((tendsto_order.mp ht).2 ε hε).exists.imp fun j h => h.le
  filter_upwards [hω j] with k hk
  exact hk.le.trans hj

end Projection.Law
#print axioms Projection.Law.refit_lower
#print axioms Projection.Law.fit_rate
#print axioms Projection.Law.trimming
