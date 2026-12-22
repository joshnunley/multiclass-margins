import Stop
import Pursuit.Perturb
/-! The bound for large negative margins: a path stopped at a sphere. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Radial clipping to a ball. -/
def clip (q : ℝ) (x : Ev r) : Ev r := if ‖x‖ ≤ q then x else (q / ‖x‖) • x

theorem clip_meas (q : ℝ) : Measurable (clip (r := r) q) :=
  Measurable.ite (measurableSet_le measurable_norm measurable_const) measurable_id ((measurable_const.div measurable_norm).smul measurable_id)

theorem clip_norm {q : ℝ} (h : 0 ≤ q) (x : Ev r) : ‖clip q x‖ ≤ q := by
  unfold clip; split_ifs with h1
  · exact h1
  · have h1 := not_le.mp h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg h (norm_nonneg _)), div_mul_cancel₀ _ (h.trans_lt h1).ne']

theorem clip_sub {q e : ℝ} (h : 0 ≤ q) (he : 0 ≤ e) {x : Ev r} (hx : ‖x‖ ≤ q + e) : ‖clip q x - x‖ ≤ e := by
  unfold clip; split_ifs with h1
  · simpa using he
  · have h1 := not_le.mp h1
    have h2 := h.trans_lt h1
    have h3 : q / ‖x‖ ≤ 1 := (div_le_one h2).mpr h1.le
    have h4 : (q / ‖x‖) • x - x = (q / ‖x‖ - 1) • x := by rw [sub_smul, one_smul]
    rw [h4, norm_smul, Real.norm_eq_abs, abs_of_nonpos (by linarith), neg_sub, sub_mul, one_mul, div_mul_cancel₀ _ h2.ne']
    linarith

theorem act_le_trace {a q : Mt r} (hq : q.IsHermitian) (h : q * q = a) (x : Ev r) : ‖act q x‖ ^ 2 ≤ a.trace * ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, ← h, Matrix.trace, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 : act q x i = ∑ j, q i j * x j := rfl
  have h2 : (q * q).diag i = ∑ j, q i j ^ 2 := by
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    have : q j i = q i j := by simpa using hq.apply i j
    rw [this, sq]
  rw [h1, h2, Real.norm_eq_abs, sq_abs]
  simp_rw [Real.norm_eq_abs, sq_abs]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

/-- The fourth moment of the standard Gaussian vector. -/
def four (r : ℕ) : ℝ := ∫ x : Ev r, ‖x‖ ^ 4 ∂(gau 1)

theorem four_int (a : Mt r) : Integrable (fun x : Ev r => ‖x‖ ^ 4) (gau a) := by
  have h : MemLp (id : Ev r → Ev r) (4 : ℕ) (gau a) := IsGaussian.memLp_id _ _ (by simp)
  exact h.integrable_norm_pow (by norm_num)

theorem four_nonneg (r : ℕ) : 0 ≤ four r := integral_nonneg fun _ => by positivity

theorem four_le {a : Mt r} (ha : a.PosSemidef) : ∫ x : Ev r, ‖x‖ ^ 4 ∂(gau a) ≤ a.trace ^ 2 * four r := by
  obtain ⟨q, h1, h2⟩ := sq_tilt ha
  have e : gau a = (gau 1).map (act q) := by rw [gau_map PosSemidef.one h1, Matrix.mul_one, h2]
  rw [e, integral_map (act q).continuous.measurable.aemeasurable (by fun_prop), four, ← integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun x => by positivity) ((four_int 1).const_mul _) (Eventually.of_forall fun x => ?_)
  have h3 := pow_le_pow_left₀ (sq_nonneg _) (act_le_trace h1 h2 x) 2
  calc ‖act q x‖ ^ 4 = (‖act q x‖ ^ 2) ^ 2 := by ring
    _ ≤ _ := h3
    _ = _ := by ring

variable {C : Clock r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C ρ μ) (P : Price r)

theorem B_meas {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Measurable (Y.B s) := (Y.adapted s h0 h1).mono (Y.F.le _) le_rfl

theorem B_L : MemLp (Y.B 1) 2 μ := by
  have h1 : MemLp id 2 (μ.map (Y.B 1)) := by rw [Y.last_law]; exact IsGaussian.memLp_two_id
  exact h1.comp_of_map (B_meas Y zero_le_one le_rfl).aemeasurable

theorem second_last : second μ (Y.B 1) = 1 := by
  rw [second_map (B_meas Y zero_le_one le_rfl) Y.last_law, second_gau PosSemidef.one]

theorem diff_L {s t : ℝ} (h0 : 0 ≤ s) (h : s ≤ t) (h1 : t ≤ 1) : MemLp (Y.B t - Y.B s) 2 μ := by
  have h2 : MemLp id 2 (μ.map (Y.B t - Y.B s)) := by rw [Y.law s t h0 h h1]; exact IsGaussian.memLp_two_id
  exact h2.comp_of_map ((B_meas Y (h0.trans h) h1).sub (B_meas Y h0 (h.trans h1))).aemeasurable

/-- What is not known of the final vector at a time is the rest of the path. -/
theorem last_res {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Y.B 1 - μ[Y.B 1 | Y.F s] =ᵐ[μ] Y.B 1 - Y.B s := by
  have hd := (B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1)
  have hs : MemLp (Y.B s) 2 μ := by
    have := (B_L Y).sub (diff_L Y h0 h1 le_rfl); rwa [sub_sub_cancel] at this
  have h2 := cond_fresh (Y.F.le s) (Y.adapted s h0 h1) hd (Y.indep s 1 h0 h1 le_rfl) (Y.law s 1 h0 h1 le_rfl)
    (Ψ := fun p : Ev r × Ev r => p.2) (Continuous.stronglyMeasurable (by fun_prop)) ((diff_L Y h0 h1 le_rfl).integrable one_le_two)
  have h3 : ∫ x, x ∂(gau (C.S 1 - C.S s)) = 0 := integral_id_multivariateGaussian
  have h4 := condExp_add (m := Y.F s) ((diff_L Y h0 h1 le_rfl).integrable one_le_two) (hs.integrable one_le_two)
  rw [sub_add_cancel] at h4
  have h5 : μ[Y.B s | Y.F s] = Y.B s := condExp_of_stronglyMeasurable (Y.F.le s) (Y.adapted s h0 h1).stronglyMeasurable (hs.integrable one_le_two)
  filter_upwards [h2, h4] with ω a1 a2
  rw [Pi.sub_apply, Pi.sub_apply, a2, Pi.add_apply, h5]
  have a3 : (μ[Y.B 1 - Y.B s | Y.F s]) ω = 0 := a1.trans h3
  rw [a3, zero_add]

theorem res_last {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : Y.res (Y.B 1) s = 1 - C.S s := by
  have h2 := Y.law s 1 h0 h1 le_rfl
  rw [Flow.res, second_congr (last_res Y h0 h1), second_map ((B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1)) h2,
    second_gau (C.mono s 1 h0 h1 le_rfl), C.last]

theorem budGrid_eq {n : ℕ} (hn : 0 < n) : budGrid C P n = Y.grid P (Y.B 1) n := by
  rw [Y.grid_split, budGrid, second_last]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := frac_mem hn (Finset.mem_range.mp hj).le
  rw [res_last Y h.1 h.2]

/-- **The budget is the cost of the final Gaussian vector.** -/
theorem budget_eq : budget C P = Y.cost P (Y.B 1) := iInf_congr fun n => budGrid_eq Y P (Nat.succ_pos n)

include Y in
theorem budGrid_tendsto : Tendsto (budGrid C P) atTop (𝓝 (budget C P)) := by
  rw [budget_eq Y]
  refine (Y.grid_tendsto P (B_L Y)).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (budGrid_eq Y P hn).symm

/-- Increments of the schedule become uniformly small. -/
theorem clock_small (C : Clock r) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ k < n,
    (C.S (((k + 1 : ℕ) : ℝ) / n) - C.S ((k:ℝ) / n)).trace ≤ ε := by
  have hc : ContinuousOn (fun t => (C.S t).trace) (Icc 0 1) :=
    (Continuous.matrix_trace continuous_id).comp_continuousOn C.cont
  have hu := isCompact_Icc.uniformContinuousOn_of_continuous hc
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  obtain ⟨n₀, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0:ℝ) < n₀ := (one_div_pos.mpr hδ).trans hn
  refine ⟨n₀, by exact_mod_cast hn0, fun n hnn k hk => ?_⟩
  have hnr : (n₀:ℝ) ≤ n := by exact_mod_cast hnn
  have hnp : (0:ℝ) < n := hn0.trans_le hnr
  have hn' : 0 < n := by exact_mod_cast hnp
  have := h _ (frac_mem hn' hk) _ (frac_mem hn' hk.le) (by
    rw [Real.dist_eq, ← sub_div]
    push_cast
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    calc 1 / (n:ℝ) ≤ 1 / n₀ := one_div_le_one_div_of_le hn0 hnr
      _ ≤ δ := by rw [div_le_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith)
  rw [Real.dist_eq] at this
  rw [Matrix.trace_sub]
  exact (le_abs_self _).trans this

/-- One increment on a grid. -/
def inc (N k : ℕ) (ω : Ω) : Ev r := Y.B (((k + 1 : ℕ) : ℝ) / N) ω - Y.B ((k:ℝ) / N) ω

/-- The path has left the ball by the `k`th date. -/
def hit (q : ℝ) (N k : ℕ) : Set Ω := {ω | ∃ j ≤ k, q ≤ ‖Y.B ((j:ℝ) / N) ω‖}

theorem hit_meas (q : ℝ) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) : MeasurableSet[Y.F ((k:ℝ) / N)] (hit Y q N k) := by
  have e : hit Y q N k = ⋃ j ∈ Finset.range (k + 1), {ω | q ≤ ‖Y.B ((j:ℝ) / N) ω‖} := by
    ext ω; simp only [hit, mem_ofPred_eq, Finset.mem_range, Nat.lt_succ_iff, mem_iUnion, exists_prop]
  rw [e]
  refine Finset.measurableSet_biUnion _ fun j hj => ?_
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 := frac_mem hN (hj'.trans hk)
  have h2 : Measurable[Y.F ((k:ℝ) / N)] (Y.B ((j:ℝ) / N)) := (Y.adapted _ h1.1 h1.2).mono (Y.F.mono (frac_mono N hj')) le_rfl
  exact @measurableSet_le _ _ _ _ _ (Y.F ((k:ℝ) / N)) _ _ _ _ _ (@measurable_const _ _ _ (Y.F ((k:ℝ) / N)) q) (measurable_norm.comp h2)

theorem steps {N : ℕ} (hN : 0 < N) {χ : ℕ → Ω → ℝ} (h : ∀ k < N, Measurable[Y.F ((k:ℝ) / N)] (χ k))
    (h0 : ∀ k ω, 0 ≤ χ k ω) (h1 : ∀ k ω, χ k ω ≤ 1) :
    Steps μ (fun k => Y.F ((k:ℝ) / N)) N (fun k => C.S (((k + 1 : ℕ) : ℝ) / N) - C.S ((k:ℝ) / N)) (inc Y N) χ where
  mono := fun _ _ h => Y.F.mono (frac_mono N h)
  le := fun _ => Y.F.le _
  psd := fun k hk => C.mono _ _ (frac_mem hN hk.le).1 (frac_mono N (Nat.le_succ k)) (frac_mem hN hk).2
  gm := fun k hk => (Y.adapted _ (frac_mem hN hk).1 (frac_mem hN hk).2).sub
    ((Y.adapted _ (frac_mem hN hk.le).1 (frac_mem hN hk.le).2).mono (Y.F.mono (frac_mono N (Nat.le_succ k))) le_rfl)
  gl := fun k hk => Y.law _ _ (frac_mem hN hk.le).1 (frac_mono N (Nat.le_succ k)) (frac_mem hN hk).2
  gi := fun k hk => Y.indep _ _ (frac_mem hN hk.le).1 (frac_mono N (Nat.le_succ k)) (frac_mem hN hk).2
  cm := h
  c0 := h0
  c1 := h1

open Classical in
/-- The multiplier of the increments after the exit. -/
def gone (q : ℝ) (N k : ℕ) (ω : Ω) : ℝ := if ω ∈ hit Y q N k then 1 else 0

theorem gone_mem (q : ℝ) (N k : ℕ) (ω : Ω) : gone Y q N k ω = 0 ∨ gone Y q N k ω = 1 := by
  unfold gone; split_ifs <;> simp

theorem gone_meas (q : ℝ) {N : ℕ} (hN : 0 < N) {k : ℕ} (hk : k ≤ N) : Measurable[Y.F ((k:ℝ) / N)] (gone Y q N k) :=
  Measurable.ite (hit_meas Y q hN hk) measurable_const measurable_const

/-- The stopped path. -/
def held (q : ℝ) (N k : ℕ) (ω : Ω) : Ev r := ∑ i ∈ Finset.Ico 0 k, (1 - gone Y q N i ω) • inc Y N i ω

theorem held_spec {q : ℝ} (hq : 0 < q) (N : ℕ) {ω : Ω} (h0 : Y.B 0 ω = 0) {e : ℝ} (_ : 0 ≤ e) :
    ∀ m, (∀ k < m, ‖inc Y N k ω‖ ≤ e) →
    (ω ∉ hit Y q N m → held Y q N m ω = Y.B ((m:ℝ) / N) ω ∧ ‖held Y q N m ω‖ < q) ∧
    (ω ∈ hit Y q N m → q ≤ ‖held Y q N m ω‖ ∧ ‖held Y q N m ω‖ ≤ q + e) := by
  intro m
  induction m with
  | zero =>
    intro _
    have h1 : ω ∉ hit Y q N 0 := by
      rintro ⟨j, hj, h⟩
      obtain rfl := Nat.le_zero.mp hj
      rw [Nat.cast_zero, zero_div, h0, norm_zero] at h
      exact hq.not_ge h
    refine ⟨fun _ => ?_, fun h => absurd h h1⟩
    rw [Nat.cast_zero, zero_div, h0]
    simpa [held] using hq
  | succ m ih =>
    intro he
    obtain ⟨i1, i2⟩ := ih fun k hk => he k (hk.trans (Nat.lt_succ_self m))
    have hs : held Y q N (m + 1) ω = held Y q N m ω + (1 - gone Y q N m ω) • inc Y N m ω := Finset.sum_Ico_succ_top (Nat.zero_le m) _
    by_cases hm : ω ∈ hit Y q N m
    · have g : gone Y q N m ω = 1 := if_pos hm
      rw [g, sub_self, zero_smul, add_zero] at hs
      rw [hs]
      have hm' : ω ∈ hit Y q N (m + 1) := by obtain ⟨j, hj, h⟩ := hm; exact ⟨j, hj.trans (Nat.le_succ m), h⟩
      exact ⟨fun h => absurd hm' h, fun _ => i2 hm⟩
    · have g : gone Y q N m ω = 0 := if_neg hm
      obtain ⟨i3, i4⟩ := i1 hm
      have h2 : held Y q N (m + 1) ω = Y.B (((m + 1 : ℕ) : ℝ) / N) ω := by
        rw [hs, g, sub_zero, one_smul, i3, inc, add_sub_cancel]
      refine ⟨fun h => ⟨h2, ?_⟩, fun h => ⟨?_, ?_⟩⟩
      · rw [h2]; by_contra! h3
        exact h ⟨m + 1, le_rfl, h3⟩
      · obtain ⟨j, hj, h3⟩ := h
        rcases Nat.lt_or_ge j (m + 1) with h4 | h4
        · exact absurd ⟨j, Nat.lt_succ_iff.mp h4, h3⟩ hm
        · obtain rfl := le_antisymm hj h4
          rw [h2]; exact h3
      · rw [hs, g, sub_zero, one_smul]
        exact (norm_add_le _ _).trans (add_le_add i4.le (he m (Nat.lt_succ_self m)))

theorem start_ae (hC : C.S 0 = 0) : ∀ᵐ ω ∂μ, Y.B 0 ω = 0 := by
  have h1 := Y.start_law
  rw [hC, gau_zero] at h1
  have h2 : ∀ᵐ x ∂(μ.map (Y.B 0)), x = 0 := by rw [h1]; exact (ae_dirac_iff (measurableSet_singleton 0)).mpr rfl
  exact ae_of_ae_map (B_meas Y le_rfl zero_le_one).aemeasurable h2

theorem tele (C : Clock r) (N : ℕ) {j : ℕ} (hj : j ≤ N) (hN : 0 < N) (M : Mt r) :
    ∑ i ∈ Finset.Ico j N, (M * (C.S (((i + 1 : ℕ) : ℝ) / N) - C.S ((i:ℝ) / N))).trace = (M * (1 - C.S ((j:ℝ) / N))).trace := by
  rw [← Matrix.trace_sum, ← Matrix.mul_sum, Finset.sum_Ico_sub (fun i : ℕ => C.S ((i:ℝ) / N)) hj, frac_last hN, C.last]

theorem gone_sq (q : ℝ) (N k : ℕ) (ω : Ω) : gone Y q N k ω ^ 2 = gone Y q N k ω := by
  rcases gone_mem Y q N k ω with h | h <;> rw [h] <;> norm_num

theorem steps_gone (q : ℝ) {N : ℕ} (hN : 0 < N) :
    Steps μ (fun k => Y.F ((k:ℝ) / N)) N (fun k => C.S (((k + 1 : ℕ) : ℝ) / N) - C.S ((k:ℝ) / N)) (inc Y N) (gone Y q N) :=
  steps Y hN (fun _ hk => gone_meas Y q hN hk.le) (fun k ω => by rcases gone_mem Y q N k ω with h | h <;> rw [h]; norm_num)
    (fun k ω => by rcases gone_mem Y q N k ω with h | h <;> rw [h]; norm_num)

theorem steps_held (q : ℝ) {N : ℕ} (hN : 0 < N) :
    Steps μ (fun k => Y.F ((k:ℝ) / N)) N (fun k => C.S (((k + 1 : ℕ) : ℝ) / N) - C.S ((k:ℝ) / N)) (inc Y N) (fun k ω => 1 - gone Y q N k ω) :=
  steps Y hN (fun _ hk => measurable_const.sub (gone_meas Y q hN hk.le)) (fun k ω => by rcases gone_mem Y q N k ω with h | h <;> rw [h] <;> norm_num)
    (fun k ω => by rcases gone_mem Y q N k ω with h | h <;> rw [h] <;> norm_num)

/-- The path rarely leaves a large ball. -/
theorem exit_le (hC : C.S 0 = 0) {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) : μ.real (hit Y q N N) ≤ r / q ^ 2 := by
  have hs := steps_held Y q hN
  have hL : MemLp (held Y q N N) 2 μ := hs.sumL le_rfl
  have hm : MeasurableSet (hit Y q N N) := Y.F.le _ _ (hit_meas Y q hN le_rfl)
  have h1 : ∫ ω, ‖held Y q N N ω‖ ^ 2 ∂μ ≤ r := by
    have h2 := hs.trace_sum (M := 1) Matrix.isHermitian_one N (Nat.zero_le N) le_rfl
    have h3 : (1 * second μ fun ω => ∑ i ∈ Finset.Ico 0 N, (1 - gone Y q N i ω) • inc Y N i ω).trace = ∫ ω, ‖held Y q N N ω‖ ^ 2 ∂μ := by
      rw [trace_second (hs.sumL le_rfl)]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [act, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]; rfl
    rw [← h3, h2]
    have h4 := tele C N (Nat.zero_le N) hN 1
    rw [Nat.cast_zero, zero_div, hC, sub_zero, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h4
    rw [← h4]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (Finset.mem_Ico.mp hi).2
    refine mul_le_of_le_one_left (by rw [Matrix.one_mul]; exact (hs.psd i hi').trace_nonneg) ?_
    have h5 := integral_mono_of_nonneg (μ := μ) (f := fun ω => (1 - gone Y q N i ω) ^ 2) (g := fun _ => (1:ℝ)) (Eventually.of_forall fun ω => sq_nonneg _)
      (integrable_const _) (Eventually.of_forall fun ω => by rcases gone_mem Y q N i ω with h | h <;> simp [h])
    simpa using h5
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ h1
  have h6 : ∫ ω, (hit Y q N N).indicator (fun _ => q ^ 2) ω ∂μ = μ.real (hit Y q N N) * q ^ 2 := by
    rw [integral_indicator_const _ hm, smul_eq_mul]
  rw [← h6]
  refine integral_mono_ae ((integrable_const _).indicator hm) hL.integrable_norm_pow' ?_
  filter_upwards [start_ae Y hC] with ω h0
  by_cases h : ω ∈ hit Y q N N
  · rw [indicator_of_mem h]
    have := (held_spec Y hq N h0 (e := ∑ k ∈ Finset.range N, ‖inc Y N k ω‖) (Finset.sum_nonneg fun _ _ => norm_nonneg _) N fun k hk =>
      Finset.single_le_sum (f := fun k => ‖inc Y N k ω‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr hk)).2 h
    exact pow_le_pow_left₀ hq.le this.1 2
  · rw [indicator_of_notMem h]; positivity

/-- The part of the path after the exit is cheap. -/
theorem gone_cost (hC : C.S 0 = 0) {q : ℝ} (hq : 0 < q) {N : ℕ} (hN : 0 < N) :
    Y.cost P (fun ω => ∑ i ∈ Finset.Ico 0 N, gone Y q N i ω • inc Y N i ω) ≤ r / q ^ 2 * budGrid C P N := by
  have hs := steps_gone Y q hN
  set p := (r:ℝ) / q ^ 2
  have hp (i : ℕ) (hi : i ≤ N) : ∫ ω, gone Y q N i ω ^ 2 ∂μ ≤ p := by
    refine le_trans ?_ (exit_le Y hC hq hN)
    have hm : MeasurableSet (hit Y q N N) := Y.F.le _ _ (hit_meas Y q hN le_rfl)
    rw [← integral_indicator_one hm]
    refine integral_mono_of_nonneg (Eventually.of_forall fun ω => sq_nonneg _) ((integrable_const (1:ℝ)).indicator hm) (Eventually.of_forall fun ω => ?_)
    simp only [gone_sq]
    by_cases h : ω ∈ hit Y q N i
    · have h' : ω ∈ hit Y q N N := by obtain ⟨j, hj, h3⟩ := h; exact ⟨j, hj.trans hi, h3⟩
      rw [indicator_of_mem h', gone, if_pos h]; exact le_rfl
    · rw [gone, if_neg h]; exact indicator_nonneg (fun _ _ => zero_le_one) _
  have key (M : Mt r) (hM : M.PosSemidef) (j : ℕ) (hj : j ≤ N) :
      (M * second μ fun ω => ∑ i ∈ Finset.Ico j N, gone Y q N i ω • inc Y N i ω).trace ≤ p * (M * (1 - C.S ((j:ℝ) / N))).trace := by
    rw [hs.trace_sum hM.1 N hj le_rfl, ← tele C N hj hN M, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    have hi' := (Finset.mem_Ico.mp hi).2
    exact mul_le_mul_of_nonneg_right (hp i hi'.le) (trace_mul_nonneg hM (hs.psd i hi'))
  refine (Y.cost_le_grid P (hs.sumL le_rfl) hN).trans (grid_dom Y P (fun M hM => ?_) hN fun M hM j hj => ?_)
  · have := key M hM 0 (Nat.zero_le N)
    rwa [Nat.cast_zero, zero_div, hC, sub_zero] at this
  · rw [Flow.res, second_congr (hs.cond_sum hj.le)]; exact key M hM j hj.le

/-- The overshoot at the exit has small fourth moments on a fine grid. -/
theorem over_small {η : ℝ} (hη : 0 < η) (hC : C.S 0 = 0) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ N ≥ n₀,
    Integrable (fun ω => ∑ k ∈ Finset.range N, ‖inc Y N k ω‖ ^ 4) μ ∧ ∫ ω, ∑ k ∈ Finset.range N, ‖inc Y N k ω‖ ^ 4 ∂μ ≤ η := by
  obtain ⟨n₀, hn, h⟩ := clock_small C (ε := η / (r * four r + 1)) (by have := four_nonneg r; positivity)
  refine ⟨n₀, hn, fun N hN => ?_⟩
  have hN' : 0 < N := hn.trans_le hN
  have hs := steps_gone Y 1 hN'
  have hi (k : ℕ) (hk : k < N) : Integrable (fun ω => ‖inc Y N k ω‖ ^ 4) μ ∧
      ∫ ω, ‖inc Y N k ω‖ ^ 4 ∂μ ≤ (C.S (((k + 1 : ℕ) : ℝ) / N) - C.S ((k:ℝ) / N)).trace ^ 2 * four r := by
    have h1 := four_int (C.S (((k + 1 : ℕ) : ℝ) / N) - C.S ((k:ℝ) / N))
    rw [← hs.gl k hk] at h1
    refine ⟨h1.comp_measurable (hs.meas hk), ?_⟩
    have h2 := four_le (hs.psd k hk)
    rwa [← hs.gl k hk, integral_map (hs.meas hk).aemeasurable (by fun_prop)] at h2
  refine ⟨integrable_finsetSum _ fun k hk => (hi k (Finset.mem_range.mp hk)).1, ?_⟩
  rw [integral_finsetSum _ fun k hk => (hi k (Finset.mem_range.mp hk)).1]
  set δ := η / (r * four r + 1) with hδ
  have hδ0 : 0 ≤ δ := by have := four_nonneg r; positivity
  have h3 : ∑ k ∈ Finset.range N, ∫ ω, ‖inc Y N k ω‖ ^ 4 ∂μ ≤ ∑ k ∈ Finset.Ico 0 N, δ * four r * (1 * (C.S (((k + 1 : ℕ) : ℝ) / N) - C.S ((k:ℝ) / N))).trace := by
    rw [Finset.range_eq_Ico]
    refine Finset.sum_le_sum fun k hk => ((hi k (Finset.mem_Ico.mp hk).2).2).trans ?_
    have a1 := h N hN k (Finset.mem_Ico.mp hk).2
    have a2 := (hs.psd k (Finset.mem_Ico.mp hk).2).trace_nonneg
    rw [Matrix.one_mul]
    have := mul_le_mul_of_nonneg_right a1 a2
    nlinarith [mul_le_mul_of_nonneg_right this (four_nonneg r)]
  rw [← Finset.mul_sum, tele C N (Nat.zero_le N) hN' 1, Nat.cast_zero, zero_div, hC, sub_zero, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin] at h3
  refine h3.trans ?_
  have h4 : δ * (r * four r + 1) = η := div_mul_cancel₀ _ (by have := four_nonneg r; positivity)
  nlinarith

/-- **A path stopped at a sphere.** Some known displacement moves the end of the path into the ball of
radius `q` at a normalized norm that is close to `√(r / q²)`. -/
theorem halt (hC : C.S 0 = 0) {q : ℝ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) : ∃ D : Ω → Ev r, Measurable[Y.F 1] D ∧ MemLp D 2 μ ∧
    (∀ ω, ‖Y.B 1 ω + D ω‖ ≤ q) ∧ size Y P D ≤ Real.sqrt (r / q ^ 2 * budget C P) + ε := by
  set A := ‖act (P.K 1)‖ + 1 with hA
  have hA0 : 0 < A := by positivity
  set η := (ε / 2) ^ 2 / A with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨n₀, hn0, hn⟩ := over_small Y (η := η ^ 2) (by positivity) hC
  have hlim : Tendsto (fun n => Real.sqrt (r / q ^ 2 * budGrid C P n)) atTop (𝓝 (Real.sqrt (r / q ^ 2 * budget C P))) :=
    (Real.continuous_sqrt.tendsto _).comp ((budGrid_tendsto Y P).const_mul _)
  obtain ⟨N, hN1, hN2⟩ := ((hlim.eventually_lt_const (lt_add_of_pos_right _ (half_pos hε))).and (eventually_ge_atTop n₀)).exists
  have hN : 0 < N := hn0.trans_le hN2
  obtain ⟨hi, hw⟩ := hn N hN2
  have hs := steps_held Y q hN
  have hg := steps_gone Y q hN
  let T := held Y q N N
  have hTm : Measurable[Y.F 1] T := by
    have h : Measurable[Y.F ((N:ℝ) / N)] T := hs.sum_meas (j := 0) (k := N) le_rfl
    rwa [frac_last hN] at h
  have hTL : MemLp T 2 μ := hs.sumL le_rfl
  let E : Ω → Ev r := fun ω => clip q (T ω) - T ω
  let G : Ω → Ev r := fun ω => ∑ i ∈ Finset.Ico 0 N, gone Y q N i ω • inc Y N i ω
  have hGL : MemLp G 2 μ := hg.sumL le_rfl
  have hcm : Measurable[Y.F 1] fun ω => clip q (T ω) := (clip_meas q).comp hTm
  have hcL : MemLp (fun ω => clip q (T ω)) 2 μ := MemLp.of_bound (hcm.mono (Y.F.le _) le_rfl).aestronglyMeasurable q (Eventually.of_forall fun ω => clip_norm hq.le _)
  have hEL : MemLp E 2 μ := hcL.sub hTL
  refine ⟨fun ω => clip q (T ω) - Y.B 1 ω, hcm.sub (Y.adapted 1 zero_le_one le_rfl), hcL.sub (B_L Y), fun ω => ?_, ?_⟩
  · rw [add_sub_cancel]; exact clip_norm hq.le _
  have e : (fun ω => clip q (T ω) - Y.B 1 ω) =ᵐ[μ] (-1:ℝ) • G + E := by
    filter_upwards [start_ae Y hC] with ω h0
    have h1 : T ω + G ω = Y.B 1 ω := by
      have h2 : ∑ i ∈ Finset.Ico 0 N, inc Y N i ω = Y.B 1 ω := by
        have := Finset.sum_Ico_sub (fun i : ℕ => Y.B ((i:ℝ) / N) ω) (Nat.zero_le N)
        rw [frac_last hN, Nat.cast_zero, zero_div, h0, sub_zero] at this
        exact this
      rw [← h2]
      show ∑ i ∈ Finset.Ico 0 N, (1 - gone Y q N i ω) • inc Y N i ω + _ = _
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by rw [← add_smul, sub_add_cancel, one_smul]
    rw [Pi.add_apply, Pi.smul_apply, ← h1]
    simp only [E, neg_smul, one_smul]; abel
  have hE : ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ η := by
    have h1 : ∀ᵐ ω ∂μ, ‖E ω‖ ^ 2 ≤ η / 2 + (2 * η)⁻¹ * ∑ k ∈ Finset.range N, ‖inc Y N k ω‖ ^ 4 := by
      filter_upwards [start_ae Y hC] with ω h0
      set W := ∑ k ∈ Finset.range N, ‖inc Y N k ω‖ ^ 4 with hW
      have hW0 : 0 ≤ W := Finset.sum_nonneg fun _ _ => by positivity
      have h2 (k : ℕ) (hk : k < N) : ‖inc Y N k ω‖ ≤ Real.sqrt (Real.sqrt W) := by
        refine Real.le_sqrt_of_sq_le (Real.le_sqrt_of_sq_le ?_)
        have := Finset.single_le_sum (f := fun k => ‖inc Y N k ω‖ ^ 4) (fun _ _ => by positivity) (Finset.mem_range.mpr hk)
        calc (‖inc Y N k ω‖ ^ 2) ^ 2 = ‖inc Y N k ω‖ ^ 4 := by ring
          _ ≤ W := this
      have h3 := held_spec Y hq N h0 (Real.sqrt_nonneg _) N h2
      have h4 : ‖T ω‖ ≤ q + Real.sqrt (Real.sqrt W) := by
        by_cases h : ω ∈ hit Y q N N
        · exact (h3.2 h).2
        · exact (h3.1 h).2.le.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (clip_sub hq.le (Real.sqrt_nonneg _) h4) 2
      rw [Real.sq_sqrt (Real.sqrt_nonneg _)] at h5
      refine h5.trans ?_
      have h6 := sq_nonneg (Real.sqrt W - η)
      have h7 := Real.sq_sqrt hW0
      have h8 : 2 * η * Real.sqrt W ≤ η ^ 2 + W := by nlinarith
      rw [inv_mul_eq_div, div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    refine (integral_mono_ae hEL.integrable_norm_pow' ((integrable_const _).add (hi.const_mul _)) h1).trans ?_
    rw [integral_add' (integrable_const _) (hi.const_mul _), integral_const_mul]
    have h2 : (2 * η)⁻¹ * ∫ ω, ∑ k ∈ Finset.range N, ‖inc Y N k ω‖ ^ 4 ∂μ ≤ (2 * η)⁻¹ * η ^ 2 := mul_le_mul_of_nonneg_left hw (by positivity)
    have h3 : (2 * η)⁻¹ * η ^ 2 = η / 2 := by field_simp
    simp only [integral_const, probReal_univ, one_smul]
    linarith
  rw [size_congr Y P e]
  refine (size_add Y P (hGL.const_smul _) hEL).trans ?_
  have h1 : size Y P ((-1:ℝ) • G) ≤ Real.sqrt (r / q ^ 2 * budget C P) + ε / 2 := by
    rw [size_smul Y P hGL, abs_neg, abs_one, one_mul]
    exact (Real.sqrt_le_sqrt (gone_cost Y P hC hq hN)).trans hN1.le
  have h2 : size Y P E ≤ ε / 2 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, (cost_le_norm Y P hEL).trans ?_⟩
    calc ‖act (P.K 1)‖ * ∫ ω, ‖E ω‖ ^ 2 ∂μ ≤ A * η := mul_le_mul (by linarith) hE (integral_nonneg fun _ => by positivity) hA0.le
      _ = _ := by rw [hη]; field_simp
  linarith
end Multi
#print axioms Multi.halt
#print axioms Multi.budget_eq
#print axioms Multi.held_spec
#print axioms Multi.four_le
