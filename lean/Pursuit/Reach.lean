import Pursuit.Feed
import Pursuit.Ctrl
import Pursuit.Pick
/-! Feedback controls on a system reach the recursion of its schedule. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

theorem soft_tame {L B σ : ℝ} {f : Ev r → ℝ} (hf : Tame L B f) : Tame L B (soft σ f) := by
  have hb (x : Ev r) : Bdd fun ξ : Ev r => f (x + σ • ξ) := ⟨(hf.bdd_shift x).1.comp (by fun_prop), B, fun _ => hf.bdd _⟩
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have h1 : soft σ f x ≤ ∫ ξ : Ev r, (f (y + σ • ξ) + L * ‖x - y‖) ∂(stdGaussian (Ev r)) := by
      refine integral_mono (hb x).int ((hb y).int.add (integrable_const _)) fun ξ => ?_
      have := hf.lip (x + σ • ξ) (y + σ • ξ)
      rwa [add_sub_add_right_eq_sub] at this
    rw [integral_add (hb y).int (integrable_const _)] at h1
    simpa [soft] using h1
  · have h2 := norm_integral_le_of_norm_le_const (μ := stdGaussian (Ev r)) (f := fun ξ => f (x + σ • ξ)) (C := B)
      (Eventually.of_forall fun ξ => by rw [Real.norm_eq_abs]; exact hf.bdd _)
    simpa [soft] using h2

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The state under a feedback control. -/
def System.state (Y : System S ρ μ) (n : ℕ) (e : ℕ → Θ → Ev r → Ev r) : ℕ → Ω → Ev r
  | 0 => 0
  | k + 1 => fun ω => Y.state n e k ω + (Y.dB n k ω + S.fl n k • act (S.fb n k) (e k (Y.mark ω) (Y.state n e k ω)))

theorem System.state_meas (Y : System S ρ μ) {n : ℕ} (hn : 0 < n) {e : ℕ → Θ → Ev r → Ev r}
    (he : ∀ k, Measurable (Function.uncurry (e k))) : ∀ k ≤ S.m * n, Measurable[Y.at n k] (Y.state n e k) := by
  intro k
  induction k with
  | zero => intro _; exact measurable_const
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : Measurable[Y.at n k] fun ω => e k (Y.mark ω) (Y.state n e k ω) := (he k).comp ((Y.mark_at n k).prodMk h1)
    have h3' : Continuous fun x : Ev r => S.fl n k • act (S.fb n k) x := (act (S.fb n k)).continuous.const_smul (S.fl n k)
    have h3 := h3'.measurable
    have h4 : Measurable[Y.at n k] fun ω => S.fl n k • act (S.fb n k) (e k (Y.mark ω) (Y.state n e k ω)) := h3.comp h2
    have hmon := Y.at_mono n (Nat.le_succ k)
    exact (h1.mono hmon le_rfl).add ((Y.dB_meas hn (by omega)).add (h4.mono hmon le_rfl))

/-- One step of the recursion against a feedback control. -/
theorem Drive.short {G : ℕ → MeasurableSpace Ω} {N : ℕ} {l : ℕ → ℝ} {b : ℕ → Mt r} {g v : ℕ → Ω → Ev r} {θ : Ω → Θ}
    (h : Drive μ G N l b g v) (hθ : Measurable[G 0] θ) {k : ℕ} (hk : k < N) {L B c : ℝ} {φ : Θ → Ev r → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (ht : ∀ t, Tame L B (φ t))
    (hs : ∀ ω, lm (l k) (gau (b k)) (fun x => φ (θ ω) (spot l b g v k ω + x)) ≤
      ∫ x, φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω))) ∂(gau (b k)) - l k / 2 * ⟪v k ω, act (b k) (v k ω)⟫ + c) :
    ∫ ω, lm (l k) (gau (b k)) (fun x => φ (θ ω) (spot l b g v k ω + x)) ∂μ ≤
      ∫ ω, φ (θ ω) (spot l b g v (k + 1) ω) ∂μ - l k / 2 * ∫ ω, ⟪v k ω, act (b k) (v k ω)⟫ ∂μ + c := by
  have hθ' : Measurable θ := hθ.mono (h.le 0) le_rfl
  have hs' : Measurable (spot l b g v k) := (h.spot_meas hk.le).mono (h.le k) le_rfl
  have hv' : Measurable (v k) := (h.vm k hk).mono (h.le k) le_rfl
  have hc : Continuous fun x : Ev r => l k • act (b k) x := (act (b k)).continuous.const_smul (l k)
  have i1 : Bdd fun ω => ∫ x, φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω))) ∂(gau (b k)) := by
    refine ⟨?_, B, fun ω => ?_⟩
    · have : Measurable (Function.uncurry fun (ω : Ω) (x : Ev r) => φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω)))) :=
        hφ.comp (f := fun p : Ω × Ev r => (θ p.1, spot l b g v k p.1 + (p.2 + l k • act (b k) (v k p.1))))
          (by have := hc.measurable; fun_prop)
      exact (this.stronglyMeasurable.integral_prod_right (ν := gau (b k))).measurable
    · have h1 (x : Ev r) : ‖φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω)))‖ ≤ B := by
        rw [Real.norm_eq_abs]; exact (ht _).bdd _
      have h2 := norm_integral_le_of_norm_le_const (μ := gau (b k)) (Eventually.of_forall h1)
      simpa using h2
  have i2 : Bdd fun ω => lm (l k) (gau (b k)) fun x => φ (θ ω) (spot l b g v k ω + x) :=
    ⟨lm_meas (γ := gau (b k)) (hφ.comp (f := fun p : Ω × Ev r => (θ p.1, spot l b g v k p.1 + p.2)) (by fun_prop)), B,
      fun ω => lm_bound (h.nonneg k) ((ht _).bdd_shift _) fun _ => (ht _).bdd _⟩
  have i3 := i1.int.sub ((h.price_int hk).const_mul (l k / 2))
  have h1 := integral_mono i2.int (i3.add (integrable_const c)) hs
  have h2 : ∫ ω, (∫ x, φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω))) ∂(gau (b k)) - l k / 2 * ⟪v k ω, act (b k) (v k ω)⟫ + c) ∂μ =
      ∫ ω, φ (θ ω) (spot l b g v (k + 1) ω) ∂μ - l k / 2 * ∫ ω, ⟪v k ω, act (b k) (v k ω)⟫ ∂μ + c := by
    rw [h.average hθ hk hφ ht, ← integral_const_mul, ← integral_sub i1.int ((h.price_int hk).const_mul _)]
    have h3 := integral_add i3 (integrable_const (μ := μ) c)
    simp only [integral_const, probReal_univ, one_smul] at h3
    exact h3
  exact h1.trans h2.le

/-- Roots of the steps of a grid. -/
theorem Sched.roots (S : Sched r) : ∃ c : ℝ, 1 ≤ c ∧ ∀ n : ℕ, 0 < n → c ^ 2 ≤ n → ∀ k < S.m * n, ∃ κ : Mt r, ∃ δ : ℝ, κ.IsHermitian ∧
    κ * κ = S.fb n k ∧ ‖act κ‖ ≤ δ ∧ 0 ≤ δ ∧ δ ≤ 1 ∧ δ ^ 4 = c ^ 4 / (n:ℝ) ^ 2 := by
  choose q hq hqq using fun j => sq_tilt (S.psd j)
  have hc0 : 0 ≤ ∑ j ∈ Finset.range S.m, ‖act (q j)‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  refine ⟨1 + ∑ j ∈ Finset.range S.m, ‖act (q j)‖, by linarith, fun n hn hcn k hk => ?_⟩
  set c := 1 + ∑ j ∈ Finset.range S.m, ‖act (q j)‖ with hc
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n:ℝ) := Real.sqrt_pos.mpr hn'
  have hs2 : √(n:ℝ) * √(n:ℝ) = n := Real.mul_self_sqrt hn'.le
  have hj := (step_dates hn hk).1
  have hqc : ‖act (q (k / n))‖ ≤ c := by
    have := Finset.single_le_sum (f := fun j => ‖act (q j)‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hj)
    linarith
  have hc1 : 0 ≤ c := by linarith
  refine ⟨(√(n:ℝ))⁻¹ • q (k / n), c / √(n:ℝ), ?_, ?_, ?_, by positivity, ?_, ?_⟩
  · unfold IsHermitian; rw [conjTranspose_smul, (hq _).eq]; simp
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hqq, ← mul_inv, hs2, Sched.fb, one_div]
  · have e : act ((√(n:ℝ))⁻¹ • q (k / n)) = (√(n:ℝ))⁻¹ • act (q (k / n)) := by rw [act, map_smul]
    rw [e, norm_smul, Real.norm_of_nonneg (by positivity), div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hqc (by positivity)
  · rw [div_le_one hs]; exact Real.le_sqrt_of_sq_le hcn
  · rw [div_pow]; congr 1
    calc _ = (√(n:ℝ) * √(n:ℝ)) ^ 2 := by ring
      _ = _ := by rw [hs2]

variable {L B : ℝ} {H : Joint Θ r → ℝ}

/-- Start of the recursion on a grid. -/
theorem System.start_le (Y : System S ρ μ) {f g : Θ → Ev r → ℝ} (hf : Measurable (Function.uncurry f)) (hft : ∀ θ, Tame L B (f θ))
    (hg : Measurable (Function.uncurry g)) (hgt : ∀ θ, Tame L B (g θ)) {δ : ℝ} (h : ∀ θ x, f θ x ≤ g θ x + δ) {n : ℕ} (hn : 0 < n) :
    ∫ θ, chain (coarse S.lam S.a S.m) (f θ) 0 ∂ρ ≤ ∫ ω, togo S.lam S.a n S.m 0 (g (Y.mark ω)) 0 ∂μ + δ := by
  have hgc := coarse_good S.nonneg S.a S.m
  have hmark' : Measurable Y.mark := (Y.mark_at n 0).mono (Y.at_le n 0) le_rfl
  have h5 (θ : Θ) : togo S.lam S.a n S.m 0 (g θ) = chain (coarse S.lam S.a S.m) (g θ) := by
    rw [togo_zero, chain_fine S.nonneg S.psd hn S.m (hgt _)]
  simp_rw [h5]
  have e1 : ∫ θ, chain (coarse S.lam S.a S.m) (f θ) 0 ∂(μ.map Y.mark) =
      ∫ ω, chain (coarse S.lam S.a S.m) (f (Y.mark ω)) 0 ∂μ :=
    integral_map (f := fun θ => chain (coarse S.lam S.a S.m) (f θ) 0) hmark'.aemeasurable
      ((chain_meas hf hgc).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
  rw [Y.mark_law] at e1
  have b1 : Bdd fun ω => chain (coarse S.lam S.a S.m) (f (Y.mark ω)) 0 :=
    ⟨(chain_meas hf hgc).comp (hmark'.prodMk measurable_const), B, fun ω => (chain_tame (hft _) hgc).bdd _⟩
  have b2 : Bdd fun ω => chain (coarse S.lam S.a S.m) (g (Y.mark ω)) 0 :=
    ⟨(chain_meas hg hgc).comp (hmark'.prodMk measurable_const), B, fun ω => (chain_tame (hgt _) hgc).bdd _⟩
  have h4 (ω : Ω) : chain (coarse S.lam S.a S.m) (f (Y.mark ω)) 0 ≤ chain (coarse S.lam S.a S.m) (g (Y.mark ω)) 0 + δ :=
    chain_le (hft _) (hgt _) hgc fun z => h _ _
  have h6 := integral_add b2.int (integrable_const (μ := μ) δ)
  simp only [integral_const, probReal_univ, one_smul] at h6
  rw [e1, ← h6]
  exact integral_mono b1.int (b2.int.add (integrable_const δ)) h4

/-- The terminal push. -/
theorem System.end_le (Y : System S ρ μ) {u : ℝ} (hH : BL L B H) {ψ : Θ → Ev r → ℝ} (hψ : Measurable (Function.uncurry ψ))
    (ht : ∀ θ, Tame L B (ψ θ)) {s w D : Ω → Ev r} (hs : Measurable s) (hw : MemLp w 2 μ) (hD : Measurable D)
    (he : ∀ ω, Y.B S.m ω + u • D ω = s ω + act S.final (w ω)) {δ : ℝ}
    (h : ∀ ω, ψ (Y.mark ω) (s ω) ≤ gain S.final H (toLp 2 (Y.mark ω, s ω)) (w ω) + δ) :
    ∫ ω, ψ (Y.mark ω) (s ω) ∂μ ≤ ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ - (∫ ω, ⟪w ω, act S.final (w ω)⟫ ∂μ) / 2 + δ := by
  have hmark' : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
  have hy := ip_int hw (MemLp.act' hw S.final)
  have hBm : Measurable (Y.B S.m) := (Y.adapted S.m (Nat.cast_nonneg _) le_rfl).mono (Y.F.le _) le_rfl
  have b1 : Bdd fun ω => H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) :=
    ⟨(test_meas hH).comp (f := fun ω => (Y.mark ω, Y.B S.m ω + u • D ω)) (hmark'.prodMk (hBm.add (hD.const_smul u))),
      B, fun ω => hH.bdd _⟩
  have b2 : Bdd fun ω => ψ (Y.mark ω) (s ω) := ⟨hψ.comp (hmark'.prodMk hs), B, fun ω => (ht _).bdd _⟩
  have i1 : Integrable (fun ω => H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) - ⟪w ω, act S.final (w ω)⟫ / 2) μ := b1.int.sub (hy.div_const 2)
  have h4 (ω : Ω) : ψ (Y.mark ω) (s ω) ≤ H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) - ⟪w ω, act S.final (w ω)⟫ / 2 + δ := by
    have := h ω
    rw [gain, shift_eq] at this
    rw [he]; exact this
  have h5 := integral_add i1 (integrable_const (μ := μ) δ)
  rw [integral_sub b1.int (hy.div_const 2), integral_div] at h5
  simp only [integral_const, probReal_univ, one_smul] at h5
  rw [← h5]
  exact integral_mono b2.int (i1.add (integrable_const δ)) h4

set_option maxHeartbeats 400000 in
/-- **Fitted vectors reach the recursion.** -/
theorem System.reach (Y : System S ρ μ) {u : ℝ} (hu : u ≠ 0) (hH : BL L B H) {ε : ℝ} (hε : 0 < ε) : ∃ D : Ω → Ev r,
    Measurable[Y.F S.m] D ∧ MemLp D 2 μ ∧ value (coarse S.lam S.a S.m) ρ (push S.final H) ≤
      ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ - u ^ 2 / 2 * Y.cost D + ε := by
  wlog hL : 0 ≤ L generalizing L
  · exact this (hH.mono (le_max_left L 0) le_rfl) (le_max_right _ _)
  have hB : 0 ≤ B := hH.nonneg 0
  have hp := push_BL S.pos.posSemidef hH
  let f (θ : Θ) (x : Ev r) : ℝ := push S.final H (toLp 2 (θ, x))
  have hfm : Measurable (Function.uncurry f) := test_meas hp
  have hft (θ) : Tame L B (f θ) := hp.section θ
  -- smoothing
  set e₁ := ∫ ξ : Ev r, ‖ξ‖ ∂(stdGaussian (Ev r)) with he₁
  have he0 : 0 ≤ e₁ := integral_nonneg fun _ => norm_nonneg _
  obtain ⟨σ, hσ, hσε⟩ : ∃ σ, 0 < σ ∧ L * σ * e₁ ≤ ε / 4 := by
    refine ⟨ε / 4 / (L * e₁ + 1), by positivity, ?_⟩
    have h0 : 0 < L * e₁ + 1 := by positivity
    calc L * (ε / 4 / (L * e₁ + 1)) * e₁ = ε / 4 * (L * e₁ / (L * e₁ + 1)) := by ring
      _ ≤ ε / 4 * 1 := mul_le_mul_of_nonneg_left ((div_le_one h0).mpr (by linarith)) (by positivity)
      _ = _ := mul_one _
  let fs (θ : Θ) : Ev r → ℝ := soft σ (f θ)
  have hsm := soft_meas hfm σ
  have hfs (θ) : Tame L B (fs θ) := soft_tame (hft θ)
  have hclose (θ x) := abs_le.mp ((soft_close hσ.le (hft θ) x).trans hσε)
  obtain ⟨L₁, M₁, hL₁, hM₁, hflat⟩ := soft_flat r hσ hB
  obtain ⟨M₂, hM₂, hgrad⟩ := togo_flat (m := S.m) S.nonneg S.psd hsm.1 hfs hsm.2
    (fun θ => hflat (f θ) (hfm.comp measurable_prodMk_left) (hft θ).bdd) S.m le_rfl
  obtain ⟨K, hK, hshort⟩ := short_step r (S.nonneg S.m) hL₁ (hM₁.trans hM₂) (B := B)
  obtain ⟨c, hc, hroots⟩ := S.roots
  -- a fine grid
  obtain ⟨n, hn1⟩ := exists_nat_ge (max (c ^ 2) (S.m * K * c ^ 4 / (ε / 4)))
  have hcn : c ^ 2 ≤ n := (le_max_left _ _).trans hn1
  have hn' : (0:ℝ) < n := lt_of_lt_of_le (by positivity) hcn
  have hn : 0 < n := by exact_mod_cast hn'
  have herr : ((S.m * n : ℕ) : ℝ) * (K * (c ^ 4 / (n:ℝ) ^ 2)) ≤ ε / 4 := by
    have h1 := (le_max_right (c ^ 2) (S.m * K * c ^ 4 / (ε / 4))).trans hn1
    rw [div_le_iff₀ (by positivity)] at h1
    have : ((S.m * n : ℕ) : ℝ) * (K * (c ^ 4 / (n:ℝ) ^ 2)) = S.m * K * c ^ 4 / n := by push_cast; field_simp
    rw [this, div_le_iff₀ hn']; linarith
  set N := S.m * n with hN
  let φ (k : ℕ) (θ : Θ) : Ev r → ℝ := togo S.lam S.a n S.m k (fs θ)
  have hφm (k) : Measurable (Function.uncurry (φ k)) := togo_meas S.nonneg hsm.1 n S.m k
  have hφt (k θ) : Tame L B (φ k θ) := togo_tame S.nonneg (hfs θ) n S.m k
  have hex (k : ℕ) : ∃ e : Θ → Ev r → Ev r, Measurable (Function.uncurry e) ∧ (k < N → ∀ θ, Flat L₁ M₂ (φ (k + 1) θ) (e θ)) := by
    by_cases hk : k < N
    · obtain ⟨e, h1, h2⟩ := hgrad n hn (k + 1) (by simp) hk
      exact ⟨e, h1, fun _ => h2⟩
    · exact ⟨fun _ _ => 0, measurable_const, fun h => absurd h hk⟩
  choose e he hef using hex
  obtain ⟨V, hVm, ⟨R, hVR⟩, hV⟩ := pick S.pos hH (show 0 < ε / 4 by positivity)
  let s := Y.state n e
  have hsmeas := Y.state_meas hn he
  let v (k : ℕ) (ω : Ω) : Ev r := if k < N then e k (Y.mark ω) (s k ω) else V (toLp 2 (Y.mark ω, s N ω))
  have hv1 {k : ℕ} (hk : k < N) : v k = fun ω => e k (Y.mark ω) (s k ω) := by funext ω; exact if_pos hk
  have hv2 : v N = fun ω => V (toLp 2 (Y.mark ω, s N ω)) := by funext ω; exact if_neg (lt_irrefl _)
  have hvm (k) (hk : k ≤ N) : Measurable[Y.at n k] (v k) := by
    rcases hk.lt_or_eq with h | rfl
    · rw [hv1 h]; exact (he k).comp ((Y.mark_at n k).prodMk (hsmeas k hk))
    · rw [hv2]
      have h1 : Measurable fun p : Θ × Ev r => (toLp 2 (p.1, p.2) : Joint Θ r) := (WithLp.prod_continuous_toLp 2 Θ (Ev r)).measurable
      exact (hVm.comp h1).comp ((Y.mark_at n N).prodMk (hsmeas N le_rfl))
  have hvb (k) (hk : k ≤ N) : MemLp (v k) 2 μ := by
    rcases hk.lt_or_eq with h | rfl
    · refine MemLp.of_bound ((hvm k hk).mono (Y.at_le n k) le_rfl).aestronglyMeasurable L₁ (Eventually.of_forall fun ω => ?_)
      rw [hv1 h]; exact (hef k h _).small _
    · refine MemLp.of_bound ((hvm N hk).mono (Y.at_le n N) le_rfl).aestronglyMeasurable R (Eventually.of_forall fun ω => ?_)
      rw [hv2]; exact hVR _
  have hdr := Y.drive hn (v := v) (fun k hk => hvm k hk.le) fun k hk => hvb k hk.le
  have hspot (k) (hk : k ≤ N) : spot (S.fl n) (S.fb n) (Y.dB n) v k = s k := by
    induction k with
    | zero => funext ω; simp [spot, s, System.state]
    | succ k ih =>
      funext ω
      rw [spot_succ, ih (by omega), hv1 (by omega : k < N)]; rfl
  -- the recursion against the control
  have hchain (k) (hk : k ≤ N) : ∫ ω, φ 0 (Y.mark ω) 0 ∂μ ≤ ∫ ω, φ k (Y.mark ω) (spot (S.fl n) (S.fb n) (Y.dB n) v k ω) ∂μ -
      ∑ i ∈ Finset.range k, S.fl n i / 2 * ∫ ω, ⟪v i ω, act (S.fb n i) (v i ω)⟫ ∂μ + k * (K * (c ^ 4 / (n:ℝ) ^ 2)) := by
    induction k with
    | zero => simp [spot]
    | succ k ih =>
      have hk' : k < N := by omega
      obtain ⟨κ, δ, r1, r2, r3, r4, r5, r6⟩ := hroots n hn hcn k hk'
      have h1 := hdr.short (Y.mark_at n 0) hk' (hφm (k + 1)) (hφt (k + 1)) (c := K * (c ^ 4 / (n:ℝ) ^ 2)) fun ω => by
        have h2 := hshort (S.fl n k) δ κ (S.fb n k) (φ (k + 1) (Y.mark ω)) (e k (Y.mark ω)) (S.nonneg _)
          (S.mono (step_dates hn hk').1.le) r4 r5 r1 r2 r3 (hφt _ _).continuous.measurable (hφt _ _).bdd (hef k hk' _) (s k ω)
        rw [r6] at h2
        rw [hspot k hk'.le, hv1 hk']; exact h2
      have h3 : ∫ ω, φ k (Y.mark ω) (spot (S.fl n) (S.fb n) (Y.dB n) v k ω) ∂μ =
          ∫ ω, lm (S.fl n k) (gau (S.fb n k)) (fun x => φ (k + 1) (Y.mark ω) (spot (S.fl n) (S.fb n) (Y.dB n) v k ω + x)) ∂μ :=
        integral_congr_ae (Eventually.of_forall fun ω => togo_step hk' _ _)
      have h4 := ih hk'.le
      rw [h3] at h4
      rw [Finset.sum_range_succ]
      push_cast
      linarith
  have h1 := hchain N le_rfl
  have h2 : value (coarse S.lam S.a S.m) ρ (push S.final H) ≤ ∫ ω, φ 0 (Y.mark ω) 0 ∂μ + ε / 4 :=
    Y.start_le hfm hft hsm.1 hfs (fun θ x => by have := (hclose θ x).1; linarith) hn
  -- the last push
  obtain ⟨d1, d2, d3⟩ := Y.wt_cost hu hn hvm hvb
  set D := u⁻¹ • mix (S.wt n) (S.m * n) v with hD
  have huD (ω : Ω) : Y.B S.m ω + u • D ω = s N ω + act S.final (v N ω) := by
    have h3 := Y.spot_last hn v ω
    have h4 : u • D ω = mix (S.wt n) (S.m * n) v ω := by
      rw [hD, Pi.smul_apply, smul_smul, mul_inv_cancel₀ hu, one_smul]
    have h5 := congrFun (hspot N le_rfl) ω
    rw [h4, ← h5]; exact h3.symm
  have h3 : ∫ ω, φ N (Y.mark ω) (s N ω) ∂μ ≤
      ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ - (∫ ω, ⟪v N ω, act S.final (v N ω)⟫ ∂μ) / 2 + (ε / 4 + ε / 4) := by
    refine Y.end_le hH (hφm N) (hφt N) ((hsmeas N le_rfl).mono (Y.at_le n N) le_rfl) (hvb N le_rfl) (d1.mono (Y.F.le _) le_rfl) huD fun ω => ?_
    have a1 := (hclose (Y.mark ω) (s N ω)).2
    have a2 := hV (toLp 2 (Y.mark ω, s N ω))
    have a3 : φ N (Y.mark ω) (s N ω) = soft σ (f (Y.mark ω)) (s N ω) := congrFun (togo_last S.lam S.a n S.m (fs (Y.mark ω))) _
    have a4 : v N ω = V (toLp 2 (Y.mark ω, s N ω)) := congrFun hv2 ω
    have a5 : f (Y.mark ω) (s N ω) = push S.final H (toLp 2 (Y.mark ω, s N ω)) := rfl
    rw [a3, a4]
    linarith
  rw [hspot N le_rfl] at h1
  refine ⟨D, d1, d2, ?_⟩
  have h4 : ∑ i ∈ Finset.range N, S.fl n i / 2 * ∫ ω, ⟪v i ω, act (S.fb n i) (v i ω)⟫ ∂μ =
      (∑ i ∈ Finset.range N, S.fl n i * ∫ ω, ⟪v i ω, act (S.fb n i) (v i ω)⟫ ∂μ) / 2 := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
  rw [h4] at h1
  linarith
end Projection.Law
#print axioms Projection.Law.System.reach
