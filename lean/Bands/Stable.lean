import Bands.Smooth
import Bands.Dims

/-! Noise stability, equation (NS) of the paper, and the last assertion of Lemma 4. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Complex
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-! ### The noisy copy -/

section copy
variable {n d r : ℕ}

/-- The noisy copy of the data `X` with noise `X'` and correlation `ρ`. -/
def blur (ρ : ℝ) (X X' : Mat n d) : Mat n d := ρ • X + √(1 - ρ ^ 2) • X'

lemma measurable_blur (ρ : ℝ) : Measurable fun p : Mat n d × Mat n d => blur ρ p.1 p.2 := by
  refine measurable_matrix fun i j => ?_
  have h1 : Measurable fun p : Mat n d × Mat n d => p.1 i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst)
  have h2 : Measurable fun p : Mat n d × Mat n d => p.2 i j :=
    (measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_snd)
  exact (h1.const_mul ρ).add (h2.const_mul _)

lemma blur_gm {ρ s : ℝ} (hs : ρ ^ 2 + s ^ 2 = 1) :
    ((gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin d))).map
      (fun p => fun i => ρ • p.1 i + s • p.2 i) = gm (Fin n) (Fin d) := by
  have hm : Measurable (fun p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ) =>
      fun i => ρ • p.1 i + s • p.2 i) := by fun_prop
  have := Measure.isProbabilityMeasure_map
    (μ := (gm (Fin n) (Fin d)).prod (gm (Fin n) (Fin d))) hm.aemeasurable
  apply ext_char
  intro a
  rw [integral_map hm.aemeasurable (continuous_char a).aestronglyMeasurable, char_gm]
  have h : ∀ p : (Fin n → Fin d → ℝ) × (Fin n → Fin d → ℝ),
      cexp ((∑ i, (ρ • p.1 i + s • p.2 i) ⬝ᵥ a i : ℝ) * I) =
      cexp ((∑ i, p.1 i ⬝ᵥ (ρ • a) i : ℝ) * I) * cexp ((∑ i, p.2 i ⬝ᵥ (s • a) i : ℝ) * I) := by
    intro p
    rw [← Complex.exp_add, ← add_mul, ← ofReal_add, ← Finset.sum_add_distrib]
    congr 3
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Pi.smul_apply, add_dotProduct, smul_dotProduct, smul_dotProduct,
      dotProduct_smul, dotProduct_smul]
  have h2 : ∀ c : ℝ, (∑ i, (c • a) i ⬝ᵥ (c • a) i) = c ^ 2 * ∑ i, a i ⬝ᵥ a i := by
    intro c
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring
  simp_rw [h]
  rw [integral_prod_mul (fun X : Fin n → Fin d → ℝ => cexp ((∑ i, X i ⬝ᵥ (ρ • a) i : ℝ) * I))
    (fun X : Fin n → Fin d → ℝ => cexp ((∑ i, X i ⬝ᵥ (s • a) i : ℝ) * I)), char_gm, char_gm, h2,
    h2, ← Complex.exp_add]
  congr 1
  have h3 : ((ρ ^ 2 + s ^ 2 : ℝ) : ℂ) = 1 := by rw [hs, ofReal_one]
  push_cast at h3 ⊢
  linear_combination (-(∑ i, ((a i ⬝ᵥ a i : ℝ) : ℂ)) / 2) * h3

/-- The noisy copy has the law of the data. -/
theorem blur_law {ρ : ℝ} (hρ : ρ ^ 2 ≤ 1) :
    MeasurePreserving (fun p : Mat n d × Mat n d => blur ρ p.1 p.2)
      ((gmat (Fin n) (Fin d)).prod (gmat (Fin n) (Fin d))) (gmat (Fin n) (Fin d)) :=
  ⟨measurable_blur ρ, blur_gm (by rw [Real.sq_sqrt (by linarith)]; ring)⟩

/-- The size of the change of the data in the noisy copy. -/
def drift (ρ : ℝ) : ℝ := (1 - ρ) + √(1 - ρ ^ 2)

lemma drift_tendsto : Tendsto drift (𝓝[<] 1) (𝓝 0) := by
  have h : Continuous drift := by unfold drift; fun_prop
  have h1 := h.tendsto 1
  rw [show drift 1 = 0 by simp [drift]] at h1
  exact h1.mono_left nhdsWithin_le_nhds

lemma scaled_drift (ρ t : ℝ) (X X' : Mat n d) :
    t • X - t • blur ρ X X' = (1 - ρ) • (t • X) - √(1 - ρ ^ 2) • (t • X') := by
  unfold blur; module

lemma drift_mul {L c N ρ t : ℝ} (hL : 0 ≤ L) (hρ : ρ ≤ 1) {X X' : Mat n d}
    (h : Tame (t • X) L c N) (h' : Tame (t • X') L c N) (M : Mat d r) :
    ‖(t • X - t • blur ρ X X') * M‖ ≤ drift ρ * L * ‖M‖ := by
  rw [scaled_drift, Matrix.sub_mul, Matrix.smul_mul (1 - ρ), Matrix.smul_mul (√(1 - ρ ^ 2))]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg _), drift]
  have h1 := mul_le_mul_of_nonneg_left (h.mul_le hL M) (show 0 ≤ 1 - ρ by linarith)
  have h2 := mul_le_mul_of_nonneg_left (h'.mul_le hL M) (Real.sqrt_nonneg (1 - ρ ^ 2))
  linarith

lemma drift_trans {L c N ρ t : ℝ} (hL : 0 ≤ L) (hρ : ρ ≤ 1) {X X' : Mat n d}
    (h : Tame (t • X) L c N) (h' : Tame (t • X') L c N) (M : Mat n r) :
    ‖(t • X - t • blur ρ X X')ᵀ * M‖ ≤ drift ρ * L * ‖M‖ := by
  rw [scaled_drift, transpose_sub, transpose_smul (1 - ρ), transpose_smul (√(1 - ρ ^ 2)),
    Matrix.sub_mul, Matrix.smul_mul (1 - ρ), Matrix.smul_mul (√(1 - ρ ^ 2))]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith),
    abs_of_nonneg (Real.sqrt_nonneg _), drift]
  have h1 := mul_le_mul_of_nonneg_left (h.trans_le hL M) (show 0 ≤ 1 - ρ by linarith)
  have h2 := mul_le_mul_of_nonneg_left (h'.trans_le hL M) (Real.sqrt_nonneg (1 - ρ ^ 2))
  linarith

/-- Corrections of a frame are frames. -/
lemma patch_frame {A : Mat n d} {y : Mat n r} {τ γ : ℝ} {Q : Mat d r} (hQ : Frame Q) :
    ∀ k, Frame (patch A y τ γ Q k)
  | 0 => hQ
  | k + 1 => move_frame γ (patch_frame hQ k) (orthogonal (patch_frame hQ k) _)

end copy

/-! ### Two notions of stability -/

section notions
variable {n d : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- The joint law of the seed, the data and the noise. -/
def trial (μ : ∀ k, Measure (Ω k)) (n d : ℕ → ℕ) (k : ℕ) :
    Measure (Ω k × Mat (n k) (d k) × Mat (n k) (d k)) :=
  (μ k).prod ((gmat (Fin (n k)) (Fin (d k))).prod (gmat (Fin (n k)) (Fin (d k))))

instance (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)] (k : ℕ) :
    IsProbabilityMeasure (trial μ n d k) := by unfold trial; infer_instance

/-- The distance between the outputs for the data and for the noisy copy, with the same seed. -/
def jolt {p q : ℕ → ℕ} (F : ∀ k, Ω k → Mat (n k) (d k) → Mat (p k) (q k)) (ρ : ℝ) (k : ℕ)
    (x : Ω k × Mat (n k) (d k) × Mat (n k) (d k)) : ℝ :=
  ‖F k x.1 x.2.1 - F k x.1 (blur ρ x.2.1 x.2.2)‖

/-- **Noise stability**, equation (NS) of the paper. The mean square distance between the outputs
for the data and for a noisy copy tends to zero when first the size and then the correlation goes to
its limit. -/
def Stable (μ : ∀ k, Measure (Ω k)) {p q : ℕ → ℕ}
    (F : ∀ k, Ω k → Mat (n k) (d k) → Mat (p k) (q k)) : Prop :=
  Tendsto (fun ρ => limsup (fun k => ∫⁻ x, ENNReal.ofReal (jolt F ρ k x ^ 2) ∂trial μ n d k)
    atTop) (𝓝[<] 1) (𝓝 0)

/-- Stability in probability, in units of `s k`. -/
def Steady (μ : ∀ k, Measure (Ω k)) {p q : ℕ → ℕ}
    (F : ∀ k, Ω k → Mat (n k) (d k) → Mat (p k) (q k)) (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ θ : ℝ≥0∞, 0 < θ → ∀ᶠ ρ in 𝓝[<] (1 : ℝ), ∀ᶠ k in atTop,
    trial μ n d k {x | ε * s k ≤ jolt F ρ k x} ≤ θ

/-- For frames, stability in probability implies noise stability. -/
theorem stable_of_steady {r : ℕ} {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {F : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r} (hF : ∀ k ω X, Frame (F k ω X))
    (h : Steady μ F fun _ => 1) : Stable μ F := by
  refine ENNReal.tendsto_nhds_zero.2 fun ε hε => ?_
  obtain ⟨x, -, hx0, hx⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  have hx0 : 0 < x := ENNReal.ofReal_pos.1 hx0
  have hθ : 0 < x / (2 * (4 * r + 1)) := by positivity
  filter_upwards [h (√(x / 2)) (by positivity) _ (ENNReal.ofReal_pos.2 hθ)] with ρ hρ
  refine limsup_le_of_le (h := ?_)
  filter_upwards [hρ] with k hk
  set P := trial μ n d k with hP
  set S := {x' | √(x / 2) * 1 ≤ jolt F ρ k x'} with hS
  have hb : ∀ z, ENNReal.ofReal (jolt F ρ k z ^ 2) ≤ ENNReal.ofReal (x / 2) +
      (toMeasurable P S).indicator (fun _ => ENNReal.ofReal (4 * r)) z := by
    intro z
    by_cases hz : z ∈ S
    · rw [Set.indicator_of_mem (subset_toMeasurable P S hz)]
      refine le_add_of_nonneg_of_le zero_le (ENNReal.ofReal_le_ofReal ?_)
      have h1 : jolt F ρ k z ≤ √r + √r := by
        refine (norm_sub_le _ _).trans (le_of_eq ?_)
        rw [frame_norm (hF _ _ _), frame_norm (hF _ _ _)]
      calc jolt F ρ k z ^ 2 ≤ (√r + √r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = 4 * √r ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    · refine le_add_of_le_of_nonneg (ENNReal.ofReal_le_ofReal ?_) zero_le
      have h1 : jolt F ρ k z ≤ √(x / 2) := by
        rw [hS, Set.mem_ofPred_eq, not_le, mul_one] at hz; exact hz.le
      calc jolt F ρ k z ^ 2 ≤ √(x / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = _ := Real.sq_sqrt (by positivity)
  refine (lintegral_mono hb).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
    lintegral_indicator_const (measurableSet_toMeasurable P S), measure_toMeasurable]
  refine le_trans ?_ hx.le
  calc ENNReal.ofReal (x / 2) + ENNReal.ofReal (4 * r) * P S
      ≤ ENNReal.ofReal (x / 2) +
        ENNReal.ofReal (4 * r) * ENNReal.ofReal (x / (2 * (4 * r + 1))) := by gcongr
    _ = ENNReal.ofReal (x / 2 + 4 * r * (x / (2 * (4 * r + 1)))) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
          (by positivity)]
    _ ≤ ENNReal.ofReal x := by
        refine ENNReal.ofReal_le_ofReal ?_
        have h1 : 4 * r * (x / (2 * (4 * r + 1))) = x / 2 * (4 * r / (4 * r + 1)) := by
          field_simp
        have h2 : (4 * r / (4 * r + 1) : ℝ) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        rw [h1]
        have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ x / 2 by positivity)
        linarith

/-- Noise stability implies stability in probability, by Markov's inequality. -/
theorem steady_of_stable {p q : ℕ → ℕ} {μ : ∀ k, Measure (Ω k)}
    [∀ k, IsProbabilityMeasure (μ k)] {F : ∀ k, Ω k → Mat (n k) (d k) → Mat (p k) (q k)}
    (hF : ∀ k, Measurable fun x : Ω k × Mat (n k) (d k) => F k x.1 x.2) (h : Stable μ F) :
    Steady μ F fun _ => 1 := by
  intro ε hε θ hθ
  have hε2 : ENNReal.ofReal (ε ^ 2) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hc : 0 < ENNReal.ofReal (ε ^ 2) * θ := ENNReal.mul_pos hε2 hθ.ne'
  filter_upwards [h.eventually (gt_mem_nhds hc)] with ρ hρ
  filter_upwards [eventually_lt_of_limsup_lt hρ] with k hk
  have hm : Measurable fun x => ENNReal.ofReal (jolt F ρ k x ^ 2) := by
    have h1 : Measurable fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => F k x.1 x.2.1 :=
      (hF k).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
    have h2 : Measurable fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) =>
        F k x.1 (blur ρ x.2.1 x.2.2) :=
      (hF k).comp (measurable_fst.prodMk ((measurable_blur ρ).comp measurable_snd))
    have h3 : ∀ x, jolt F ρ k x ^ 2 =
        ∑ i, ∑ j, (F k x.1 x.2.1 i j - F k x.1 (blur ρ x.2.1 x.2.2) i j) ^ 2 := fun x =>
      norm_sq _
    simp_rw [h3]
    refine ENNReal.measurable_ofReal.comp (Finset.measurable_sum _ fun i _ =>
      Finset.measurable_sum _ fun j _ => Measurable.pow_const (Measurable.sub ?_ ?_) 2)
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h1)
    · exact (measurable_pi_apply j).comp ((measurable_pi_apply i).comp h2)
  have h1 := mul_meas_ge_le_lintegral₀ (μ := trial μ n d k) hm.aemeasurable
    (ENNReal.ofReal (ε ^ 2))
  have h2 : trial μ n d k {x | ε * 1 ≤ jolt F ρ k x} ≤
      trial μ n d k {x | ENNReal.ofReal (ε ^ 2) ≤ ENNReal.ofReal (jolt F ρ k x ^ 2)} := by
    refine measure_mono fun x hx => ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le ?_ 2)
    simpa using hx
  exact h2.trans ((ENNReal.mul_le_mul_iff_right hε2 ENNReal.ofReal_ne_top).1 (h1.trans hk.le))

end notions

/-! ### The corrections are stable -/

section lemma4
variable {r : ℕ} {n d : ℕ → ℕ} {u : ℝ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- The conditions of Lemma 4 on targets and a frame: sets of at most `η n` rows have small energy,
and the frame fits the targets in mean square. -/
def Admits {n d : ℕ} (η c₀ δ : ℝ) (X : Mat n d) (Y : Mat n r) (Q : Mat d r) : Prop :=
  (∀ I : Finset (Fin n), (I.card : ℝ) ≤ η * n → ∑ i ∈ I, ∑ j, Y i j ^ 2 ≤ c₀ ^ 2 * n) ∧
    ‖X * Q - Y‖ ≤ δ * √n

lemma preserved_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {f : α → β}
    {P : Measure α} {P' : Measure β} (hf : MeasurePreserving f P P') (S : Set β) :
    P (f ⁻¹' S) ≤ P' S := by
  rw [← hf.map_eq]; exact Measure.le_map_apply hf.aemeasurable S

/-- The corrections are stable in probability. -/
theorem correct_steady {a η δ L c γ N s : ℝ} (ha : 0 < a) (hc : 0 < c) (hcL : c ≤ L) (hγ : 0 < γ)
    (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1) (hs1 : s ≤ 1) (hsc : c / 4 + s ≤ c / 2)
    (hn : ∀ k, 0 < n k)
    (hgood : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
      {X | ¬ Prepares X r a η δ L c N s}) atTop (𝓝 0))
    {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]
    {Q : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r} {Y : ∀ k, Ω k → Mat (n k) (d k) → Mat (n k) r}
    (hframe : ∀ k ω X, Frame (Q k ω X))
    (hadm : Tendsto (fun k => (μ k).prod (gmat (Fin (n k)) (Fin (d k)))
      {x | ¬ Admits η (c / 4) δ x.2 (Y k x.1 x.2) (Q k x.1 x.2)}) atTop (𝓝 0))
    (hQ : Steady μ Q fun _ => 1) (hY : Steady μ Y fun k => √(n k)) (m : ℕ → ℕ) :
    Steady μ (fun k ω X => correct X (Y k ω X) a γ (Q k ω X) (m k)) fun _ => 1 := by
  intro ε hε θ hθ
  have hL : 0 < L := hc.trans_le hcL
  have hθ3 : 0 < θ / 3 := ENNReal.div_pos hθ.ne' (by norm_num)
  set q := 1 - γ * c ^ 2 / 8 with hq
  have hγc : 0 < γ * c ^ 2 := by positivity
  have hq0 : 0 ≤ q := by
    have h6 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h7 : 0 ≤ γ * L := by positivity
    linarith
  have hq1 : q < 1 := by linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 32 * L / c ^ 2 * q ^ j < ε / 2 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (32 * L / c ^ 2)
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (by positivity))).exists
  have hS0 := slope_nonneg (r := r) hL.le hγ.le
  set S := (slope L γ r + 1) ^ j with hS
  have hSpos : 0 < S := by positivity
  set e := ε / (8 * S) with he
  have he0 : 0 < e := by positivity
  have hdr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), drift ρ * L < e := by
    have h1 := drift_tendsto.mul_const L
    rw [zero_mul] at h1
    exact h1.eventually (gt_mem_nhds he0)
  have hpos : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := by
    have h1 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    filter_upwards [h1, self_mem_nhdsWithin] with ρ h1 h2 using ⟨h1, h2⟩
  filter_upwards [hQ e he0 _ hθ3, hY e he0 _ hθ3, hdr, hpos] with ρ hρQ hρY hρd hρ
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
  have hdr0 : 0 ≤ drift ρ * L := by
    have h1 : 0 ≤ drift ρ := add_nonneg (by linarith [hρ.2]) (Real.sqrt_nonneg _)
    positivity
  set G := fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Prepares X r a η δ L c N s} with hG
  set D := fun k => (μ k).prod (gmat (Fin (n k)) (Fin (d k)))
      {x | ¬ Admits η (c / 4) δ x.2 (Y k x.1 x.2) (Q k x.1 x.2)} with hD
  have hlim : Tendsto (fun k => G k + G k + G k + D k + D k) atTop (𝓝 0) := by
    simpa using (((hgood.add hgood).add hgood).add hadm).add hadm
  filter_upwards [hρQ, hρY, (ENNReal.tendsto_nhds_zero.1 hlim) _ hθ3] with k k1 k2 k3
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hsn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 hn'
  set P := trial μ n d k with hP
  have m1 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2) P _ :=
    measurePreserving_snd
  have m2 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.1) P _ :=
    measurePreserving_fst.comp m1
  have m3 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.2) P _ :=
    measurePreserving_snd.comp m1
  have m4 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) =>
      blur ρ x.2.1 x.2.2) P _ := (blur_law hρ2).comp m1
  have m5 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) =>
      (x.1, x.2.1)) P _ := (MeasurePreserving.id (μ k)).prod measurePreserving_fst
  have m6 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) =>
      (x.1, blur ρ x.2.1 x.2.2)) P _ := (MeasurePreserving.id (μ k)).prod (blur_law hρ2)
  have key : {x | ε * 1 ≤ jolt (fun k ω X => correct X (Y k ω X) a γ (Q k ω X) (m k)) ρ k x} ⊆
      ((fun x => x.2.1) ⁻¹' {X | ¬ Prepares X r a η δ L c N s} ∪
        (fun x => x.2.2) ⁻¹' {X | ¬ Prepares X r a η δ L c N s} ∪
        (fun x => blur ρ x.2.1 x.2.2) ⁻¹' {X | ¬ Prepares X r a η δ L c N s} ∪
        (fun x => (x.1, x.2.1)) ⁻¹' {x | ¬ Admits η (c / 4) δ x.2 (Y k x.1 x.2) (Q k x.1 x.2)} ∪
        (fun x => (x.1, blur ρ x.2.1 x.2.2)) ⁻¹'
          {x | ¬ Admits η (c / 4) δ x.2 (Y k x.1 x.2) (Q k x.1 x.2)}) ∪
      ({x | e * 1 ≤ jolt Q ρ k x} ∪ {x | e * √(n k) ≤ jolt Y ρ k x}) := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not, not_le,
      mul_one] at hno hx
    obtain ⟨⟨⟨⟨⟨g1, g2⟩, g3⟩, g4⟩, g5⟩, g6, g7⟩ := hno
    have r1 := g1.2 _ _ (hframe k x.1 x.2.1) g4.1 g4.2
    have r2 := g3.2 _ _ (hframe k x.1 (blur ρ x.2.1 x.2.2)) g5.1 g5.2
    have h1 := runs_close r1 r2 hc hcL (by positivity) hγ hγ1 (by positivity) hs1 hsc hdr0
      (drift_mul hL.le hρ.2.le g1.1 g2.1) (drift_trans hL.le hρ.2.le g1.1 g2.1) j (m k)
    have h2 : ‖(√(n k : ℝ))⁻¹ • Y k x.1 x.2.1 -
        (√(n k : ℝ))⁻¹ • Y k x.1 (blur ρ x.2.1 x.2.2)‖ < e := by
      rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, inv_mul_lt_iff₀ hsn,
        mul_comm]
      exact g7
    have h3 : S * (drift ρ * L + ‖Q k x.1 x.2.1 - Q k x.1 (blur ρ x.2.1 x.2.2)‖ +
        ‖(√(n k : ℝ))⁻¹ • Y k x.1 x.2.1 - (√(n k : ℝ))⁻¹ • Y k x.1 (blur ρ x.2.1 x.2.2)‖) ≤
        S * (e + e + e) :=
      mul_le_mul_of_nonneg_left (add_le_add (add_le_add hρd.le (le_of_lt g6)) h2.le) hSpos.le
    have h4 : S * (e + e + e) = 3 / 8 * ε := by rw [he]; field_simp; ring
    have h5 : ε ≤ _ := hx.trans h1
    linarith
  refine (measure_mono key).trans ((measure_union_le _ _).trans ?_)
  have hsum : θ / 3 + (θ / 3 + θ / 3) = θ := by rw [← add_assoc, ENNReal.add_thirds]
  rw [← hsum]
  refine add_le_add (le_trans ?_ k3) ((measure_union_le _ _).trans (add_le_add k1 k2))
  refine (measure_union_le _ _).trans (add_le_add ?_ (preserved_le m6 _))
  refine (measure_union_le _ _).trans (add_le_add ?_ (preserved_le m5 _))
  refine (measure_union_le _ _).trans (add_le_add ?_ (preserved_le m4 _))
  exact (measure_union_le _ _).trans (add_le_add (preserved_le m2 _) (preserved_le m3 _))

end lemma4

universe v

/-- **Lemma 4 with its last assertion.** The constants are those of the correction. When the frames
and targets are stable in probability and satisfy the conditions of the lemma with probability
tending to one, the corrected frames are noise-stable for any numbers `m k` of steps. -/
theorem stable_correction {u : ℝ} (hu : 0 < u) : ∃ c₀ C κ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < κ ∧
    ∀ a η : ℝ, 0 < a → 0 < η → ∃ δ γ K : ℝ, 0 < δ ∧ 0 < γ ∧ 0 < K ∧
      (∀ n d : ℕ, 0 < n → u ^ 2 / 2 * n ≤ d → d ≤ 2 * u ^ 2 * n →
        gmat (Fin n) (Fin d) {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K} ≤
          ENNReal.ofReal (2 * Real.exp (-(κ * n)))) ∧
      ∀ (r : ℕ) (n d : ℕ → ℕ), Growing n d u →
        ∀ (Ω : ℕ → Type v) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
          [∀ k, IsProbabilityMeasure (μ k)]
          (Q : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r)
          (Y : ∀ k, Ω k → Mat (n k) (d k) → Mat (n k) r), (∀ k ω X, Frame (Q k ω X)) →
          Tendsto (fun k => (μ k).prod (gmat (Fin (n k)) (Fin (d k)))
            {x | ¬ Admits η c₀ δ x.2 (Y k x.1 x.2) (Q k x.1 x.2)}) atTop (𝓝 0) →
          (Steady μ Q fun _ => 1) → (Steady μ Y fun k => √(n k)) → ∀ m : ℕ → ℕ,
            Stable μ fun k ω X => correct X (Y k ω X) a γ (Q k ω X) (m k) := by
  obtain ⟨L, c, κ, hc, hcL, hκ, h⟩ := correction_ready hu
  have hL : 0 < L := hc.trans_le hcL
  refine ⟨c / 4, 16 * L / c ^ 2, κ, by positivity, by positivity, hκ, fun a η ha hη => ?_⟩
  obtain ⟨δ, γ, K, s, N, hδ, hγ, hK, hγ1, hs1, hsc, hev⟩ := h a η ha hη
  refine ⟨δ, γ, K, hδ, hγ, hK, fun n d hn hd1 hd2 => ?_, ?_⟩
  · refine (measure_mono fun X hX => ?_).trans (hev n d hn hd1 hd2)
    exact fun hno => hX fun r => (hno r).1
  · intro r n d hg Ω _ μ _ Q Y hframe hadm hQ hY m
    refine stable_of_steady (fun k ω X => patch_frame (hframe k ω X) (m k)) ?_
    refine correct_steady (N := N) ha hc hcL hγ hγ1 hs1 hsc hg.pos ?_ hframe hadm hQ hY m
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (vanish_of_exp hu hκ hg (B := fun n d => {X | ¬ ∀ r, Corrects X r a η (c / 4) δ γ
        (16 * L / c ^ 2) K ∧ Prepares X r a η δ L c N s}) hev) (fun _ => bot_le) fun k => ?_
    exact measure_mono fun X hX hno => hX (hno r).2

end Band
