import Pursuit.Control
import Pursuit.Compare
/-! The cost of a fitted vector against the recursion of its schedule. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

theorem step_dates {m n k : ℕ} (hn : 0 < n) (hk : k < m * n) : k / n < m ∧ ((k / n : ℕ) : ℝ) ≤ (k : ℝ) / n ∧
    (k : ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n ∧ ((k + 1 : ℕ) : ℝ) / n ≤ ((k / n : ℕ) : ℝ) + 1 := by
  have h := grid_dates hn (j := k / n) (Nat.mod_lt k hn)
  rw [Nat.div_add_mod' k n] at h
  exact ⟨(Nat.div_lt_iff_lt_mul hn).mpr hk, h⟩

theorem act_smul (c : ℝ) (M : Mt r) (x : Ev r) : act (c • M) x = c • act M x := by rw [act, map_smul]; rfl

namespace Sched
variable (S : Sched r)

theorem cov_step {j : ℕ} (hj : j < S.m) {s t : ℝ} (hs : j ≤ s) (hs' : s ≤ j + 1) (ht : j ≤ t) (ht' : t ≤ j + 1) :
    S.cov t - S.cov s = (t - s) • S.a j := by
  rw [cov, cov, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [← sub_smul, part_of_mem (by linarith) (by linarith), part_of_mem (by linarith) (by linarith)]
    congr 1; ring
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · have h2 : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [part_of_ge (by linarith), part_of_ge (by linarith), sub_self]
    · have h2 : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [part_of_le (by linarith), part_of_le (by linarith), sub_self]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

/-- Coefficient on a step of the grid. -/
def fl (n k : ℕ) : ℝ := S.lam (k / n)
/-- Covariance of a step of the grid. -/
def fb (n k : ℕ) : Mt r := (1 / n : ℝ) • S.a (k / n)
/-- Weight of a step of the grid, and the terminal weight. -/
def wt (n k : ℕ) : Mt r := if k < S.m * n then S.fl n k • S.fb n k else S.final

theorem fb_psd (n k : ℕ) : (S.fb n k).PosSemidef := (S.psd _).smul (by positivity)

theorem wt_psd (n k : ℕ) : (S.wt n k).PosSemidef := by
  unfold wt
  split_ifs
  · exact (S.fb_psd n k).smul (S.nonneg _)
  · exact S.pos.posSemidef

theorem inv_last : S.inv S.m = S.final := by
  rw [inv, Finset.sum_eq_zero, add_zero]
  intro i hi
  have : (i:ℝ) + 1 ≤ S.m := by exact_mod_cast Finset.mem_range.mp hi
  rw [part_of_ge (by linarith)]; simp

theorem last_date {n : ℕ} (hn : 0 < n) : ((S.m * n : ℕ) : ℝ) / n = S.m := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  push_cast; field_simp

/-- The sum of the later weights is the inverse price. -/
theorem tail_wt {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ S.m * n) : tail (S.wt n) (S.m * n) k = S.inv ((k:ℝ) / n) := by
  induction hk using Nat.decreasingInduction with
  | self => rw [S.last_date hn, S.inv_last]; simp [tail, wt]
  | of_succ k hk ih =>
    obtain ⟨h0, h1, h2, h3⟩ := step_dates hn hk
    have h4 := S.inv_segment h0 h1 (h2.trans h3) (h1.trans h2) h3
    rw [tail_step _ hk.le, ih, wt, if_pos hk, eq_comm, ← sub_eq_iff_eq_add, h4, fl, fb, smul_smul]
    congr 2
    push_cast; ring

theorem tail_unit {n : ℕ} (hn : 0 < n) {k : ℕ} (hk : k ≤ S.m * n) : IsUnit (tail (S.wt n) (S.m * n) k) := by
  rw [S.tail_wt hn hk]; exact (S.inv_pos _).isUnit
end Sched

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace System
variable (Y : System S ρ μ)

/-- The increments on the grid. -/
def dB (n k : ℕ) : Ω → Ev r := Y.B (((k + 1 : ℕ) : ℝ) / n) - Y.B ((k:ℝ) / n)

theorem date_le {n k : ℕ} (hn : 0 < n) (hk : k ≤ S.m * n) : 0 ≤ (k:ℝ) / n ∧ (k:ℝ) / n ≤ S.m := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by exact_mod_cast hn)]; exact_mod_cast hk

theorem date_succ {n k : ℕ} (hn : 0 < n) (hk : k < S.m * n) :
    0 ≤ ((k + 1 : ℕ) : ℝ) / n ∧ ((k + 1 : ℕ) : ℝ) / n ≤ S.m := date_le (S := S) (k := k + 1) hn hk

theorem dB_meas {n k : ℕ} (hn : 0 < n) (hk : k < S.m * n) : Measurable[Y.at n (k + 1)] (Y.dB n k) := by
  have d1 := date_succ (S := S) hn hk
  have d0 := date_le (S := S) hn hk.le
  have h1 := Y.adapted (((k + 1 : ℕ) : ℝ) / n) d1.1 d1.2
  have h2 := (Y.adapted ((k:ℝ) / n) d0.1 d0.2).mono (Y.at_mono n (Nat.le_succ k)) le_rfl
  exact sub_meas h1 h2

theorem dB_law {n k : ℕ} (hn : 0 < n) (hk : k < S.m * n) : μ.map (Y.dB n k) = gau (S.fb n k) := by
  obtain ⟨h0, h1, h2, h3⟩ := step_dates hn hk
  have e : S.cov (((k + 1 : ℕ) : ℝ) / n) - S.cov ((k:ℝ) / n) = S.fb n k := by
    rw [S.cov_step h0 h1 (h2.trans h3) (h1.trans h2) h3, Sched.fb]
    congr 1; push_cast; ring
  rw [← e]
  exact Y.law ((k:ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) (date_le (S := S) hn hk.le).1 h2 (date_succ (S := S) hn hk).2

theorem dB_indep {n k : ℕ} (hn : 0 < n) (hk : k < S.m * n) :
    Indep (MeasurableSpace.comap (Y.dB n k) inferInstance) (Y.at n k) μ :=
  Y.indep ((k:ℝ) / n) (((k + 1 : ℕ) : ℝ) / n) (date_le (S := S) hn hk.le).1 (step_dates hn hk).2.2.1
    (date_succ (S := S) hn hk).2

/-- The increments drive the recursion with any predictable controls. -/
theorem drive {n : ℕ} (hn : 0 < n) {v : ℕ → Ω → Ev r} (hv : ∀ k < S.m * n, Measurable[Y.at n k] (v k))
    (hL : ∀ k < S.m * n, MemLp (v k) 2 μ) : Drive μ (Y.at n) (S.m * n) (S.fl n) (S.fb n) (Y.dB n) v where
  mono := Y.at_mono n
  le := Y.at_le n
  nonneg _ := S.nonneg _
  psd := S.fb_psd n
  gm _ hk := Y.dB_meas hn hk
  gl _ hk := Y.dB_law hn hk
  gi _ hk := Y.dB_indep hn hk
  vm := hv
  vL := hL

theorem sum_dB {n : ℕ} (hn : 0 < n) (ω : Ω) : ∑ k ∈ Finset.range (S.m * n), Y.dB n k ω = Y.B S.m ω := by
  have h := Finset.sum_range_sub (fun k : ℕ => Y.B ((k:ℝ) / n) ω) (S.m * n)
  rw [S.last_date hn, Nat.cast_zero, zero_div, Y.start] at h
  simpa [dB] using h

/-- Final position of a controlled path with a terminal push. -/
theorem spot_last {n : ℕ} (hn : 0 < n) (v : ℕ → Ω → Ev r) (ω : Ω) :
    spot (S.fl n) (S.fb n) (Y.dB n) v (S.m * n) ω + act S.final (v (S.m * n) ω) =
      Y.B S.m ω + ∑ i ∈ Finset.range (S.m * n + 1), act (S.wt n i) (v i ω) := by
  rw [Finset.sum_range_succ, spot, Finset.sum_add_distrib, Y.sum_dB hn, add_assoc]
  congr 2
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [Sched.wt, if_pos (Finset.mem_range.mp hi), act_smul]
  · rw [Sched.wt, if_neg (lt_irrefl _)]
end System

theorem second_smul (u : ℝ) (D : Ω → Ev r) : second μ (u • D) = u ^ 2 • second μ D := by
  ext i j
  simp only [second, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, PiLp.smul_apply]
  rw [← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only; ring)

theorem second_congr {D E : Ω → Ev r} (h : D =ᵐ[μ] E) : second μ D = second μ E := by
  ext i j
  simp only [second, Matrix.of_apply]
  refine integral_congr_ae ?_
  filter_upwards [h] with ω hω
  rw [hω]

theorem frame_smul (K : ℕ → Mt r) (G : ℕ → MeasurableSpace Ω) (N : ℕ) (u : ℝ) (D : Ω → Ev r) :
    frame μ K G N (u • D) = u ^ 2 * frame μ K G N D := by
  have h (j) : second μ (u • D - μ[u • D | G j]) = u ^ 2 • second μ (D - μ[D | G j]) := by
    rw [← second_smul]
    refine second_congr ?_
    filter_upwards [condExp_smul (μ := μ) u D (G j)] with ω hω
    simp only [Pi.sub_apply, Pi.smul_apply, hω, smul_sub]
  simp only [frame, h, second_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  rw [mul_add, Finset.mul_sum]

theorem frame_congr {K K' : ℕ → Mt r} {G : ℕ → MeasurableSpace Ω} {N : ℕ} (h : ∀ k ≤ N, K k = K' k) (D : Ω → Ev r) :
    frame μ K G N D = frame μ K' G N D := by
  rw [frame, frame, h 0 (Nat.zero_le _)]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have := Finset.mem_range.mp hj
  rw [h j this.le, h (j + 1) this]

variable {L B L' B' : ℝ} {H : Joint Θ r → ℝ}

theorem test_meas (h : BL L B H) : Measurable (Function.uncurry fun (θ : Θ) (x : Ev r) => H (toLp 2 (θ, x))) := by
  have hc : Continuous fun p : Θ × Ev r => H (toLp 2 (p.1, p.2)) :=
    h.lipschitz.continuous.comp (WithLp.prod_continuous_toLp 2 Θ (Ev r))
  exact hc.measurable

/-- **A fitted vector gains at most the recursion.** -/
theorem System.fit_le (Y : System S ρ μ) (u : ℝ) {D : Ω → Ev r} (hD : MemLp D 2 μ) (hm : Measurable[Y.F S.m] D)
    (hH : BL L B H) {f : Θ → Ev r → ℝ} (hf : Measurable (Function.uncurry f)) (ht : ∀ θ, Tame L' B' (f θ))
    (hz : ∀ θ x v, H (toLp 2 (θ, x + act S.final v)) - ⟪v, act S.final v⟫ / 2 ≤ f θ x) {n : ℕ} (hn : 0 < n) :
    ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ - u ^ 2 / 2 * Y.grid D n ≤
      ∫ θ, chain (coarse S.lam S.a S.m) (f θ) 0 ∂ρ := by
  set N := S.m * n with hN
  have hmark : Measurable[Y.at n 0] Y.mark := by
    have := Y.mark_meas
    have e : ((0:ℕ):ℝ) / n = 0 := by simp
    show Measurable[Y.F (((0:ℕ):ℝ) / n)] Y.mark
    rwa [e]
  have hmark' : Measurable Y.mark := hmark.mono (Y.at_le n 0) le_rfl
  have hX : MemLp (u • D) 2 μ := hD.const_smul u
  have hXm : AEStronglyMeasurable[Y.at n N] (u • D) μ := by
    have h1 : Measurable[Y.at n N] D := by
      show Measurable[Y.F (((S.m * n : ℕ) : ℝ) / n)] D
      rwa [S.last_date hn]
    exact (h1.const_smul u).stronglyMeasurable.aestronglyMeasurable
  obtain ⟨y, y1, y2, y3, y4⟩ := lift (Y.at_mono n) (Y.at_le n) hX hXm (fun k => (S.wt_psd n k).1) fun k hk => S.tail_unit hn hk
  have hfr : frame μ (fun k => (tail (S.wt n) N k)⁻¹) (Y.at n) N (u • D) = u ^ 2 * Y.grid D n := by
    rw [frame_smul, System.grid]
    congr 1
    exact frame_congr (fun k hk => by rw [S.tail_wt hn hk]; rfl) D
  have hdr := Y.drive hn (v := y) (fun k _ => (y1 k).measurable) fun k _ => y2 k
  have h1 := hdr.le_chain hmark hf ht N 0 (by rw [zero_add])
  rw [zero_add] at h1
  have h2 : ∫ ω, chain ((List.range' 0 N).map fun i => (S.fl n i, gau (S.fb n i))) (f (Y.mark ω))
      (spot (S.fl n) (S.fb n) (Y.dB n) y 0 ω) ∂μ = ∫ θ, chain (coarse S.lam S.a S.m) (f θ) 0 ∂ρ := by
    have e1 : ∫ θ, chain (coarse S.lam S.a S.m) (f θ) 0 ∂(μ.map Y.mark) =
        ∫ ω, chain (coarse S.lam S.a S.m) (f (Y.mark ω)) 0 ∂μ :=
      integral_map (f := fun θ => chain (coarse S.lam S.a S.m) (f θ) 0) hmark'.aemeasurable
        ((chain_meas hf (coarse_good S.nonneg S.a S.m)).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable
    rw [Y.mark_law] at e1
    rw [e1]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [← chain_fine S.nonneg S.psd hn S.m (ht _), fineSteps, List.range_eq_range']
    simp only [spot, Finset.range_zero, Finset.sum_empty]
    rfl
  rw [h2] at h1
  have hyN := ip_int (y2 N) (MemLp.act' (y2 N) S.final)
  have hsp : Measurable (spot (S.fl n) (S.fb n) (Y.dB n) y N) := (hdr.spot_meas le_rfl).mono (Y.at_le n N) le_rfl
  have hfi : Bdd fun ω => f (Y.mark ω) (spot (S.fl n) (S.fb n) (Y.dB n) y N ω) :=
    ⟨hf.comp (hmark'.prodMk hsp), B', fun ω => (ht _).bdd _⟩
  have h3 : ∫ ω, H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) ∂μ ≤
      ∫ ω, f (Y.mark ω) (spot (S.fl n) (S.fb n) (Y.dB n) y N ω) ∂μ + ∫ ω, ⟪y N ω, act S.final (y N ω)⟫ / 2 ∂μ := by
    rw [← integral_add hfi.int (hyN.div_const 2)]
    have hBm : Measurable (Y.B S.m) := (Y.adapted S.m (Nat.cast_nonneg _) le_rfl).mono (Y.F.le _) le_rfl
    have hDm : Measurable D := hm.mono (Y.F.le _) le_rfl
    have hb : Bdd fun ω => H (toLp 2 (Y.mark ω, Y.B S.m ω + u • D ω)) :=
      ⟨(test_meas hH).comp (f := fun ω => (Y.mark ω, Y.B S.m ω + u • D ω)) (hmark'.prodMk (hBm.add (hDm.const_smul u))),
        B, fun ω => hH.bdd _⟩
    refine integral_mono_ae hb.int (hfi.int.add (hyN.div_const 2)) ?_
    filter_upwards [y3] with ω hω
    have e := Y.spot_last hn y ω
    rw [hω] at e
    have := hz (Y.mark ω) (spot (S.fl n) (S.fb n) (Y.dB n) y N ω) (y N ω)
    simp only [Pi.smul_apply] at e
    rw [e] at this
    linarith
  have h4 : u ^ 2 / 2 * Y.grid D n = ∑ i ∈ Finset.Ico 0 N, S.fl n i / 2 * ∫ ω, ⟪y i ω, act (S.fb n i) (y i ω)⟫ ∂μ +
      ∫ ω, ⟪y N ω, act S.final (y N ω)⟫ / 2 ∂μ := by
    rw [hfr, Finset.sum_range_succ] at y4
    have e1 : S.wt n N = S.final := by rw [Sched.wt, if_neg (lt_irrefl _)]
    have e2 : ∑ i ∈ Finset.range N, ∫ ω, ⟪y i ω, act (S.wt n i) (y i ω)⟫ ∂μ =
        ∑ i ∈ Finset.range N, S.fl n i * ∫ ω, ⟪y i ω, act (S.fb n i) (y i ω)⟫ ∂μ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only
      rw [Sched.wt, if_pos (Finset.mem_range.mp hi), act_smul, inner_smul_right]
    rw [e1, e2] at y4
    rw [← Finset.range_eq_Ico, integral_div]
    have e3 : ∑ i ∈ Finset.range N, S.fl n i / 2 * ∫ ω, ⟪y i ω, act (S.fb n i) (y i ω)⟫ ∂μ =
        (∑ i ∈ Finset.range N, S.fl n i * ∫ ω, ⟪y i ω, act (S.fb n i) (y i ω)⟫ ∂μ) / 2 := by
      rw [Finset.sum_div]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [e3]; linarith
  linarith
end Projection.Law
#print axioms Projection.Law.System.fit_le
