import Recast
import Halt
import Access.Reach
/-! Displacements that meet the margin, on the inputs of the published prediction problem. The
schedule is shrunk a little, and the last part of the identity is left for one more step. This
gives the room that the delay condition needs. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
open Access (Input inputs before gauss Schedule Delayed)
variable {r : ℕ}

/-- The square of one coordinate as a trace. -/
theorem dot_second {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Ω → Ev r} (hX : MemLp X 2 μ) (a : Fin r → ℝ) :
    ∫ ω, (a ⬝ᵥ ofLp (X ω)) ^ 2 ∂μ = (vecMulVec a a * second μ X).trace := by
  rw [trace_second hX]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  show (a ⬝ᵥ ofLp (X ω)) ^ 2 = ⟪X ω, act (vecMulVec a a) (X ω)⟫
  have e : act (vecMulVec a a) (X ω) = toLp 2 (vecMulVec a a *ᵥ ofLp (X ω)) := rfl
  rw [e, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, vecMulVec_mulVec, sq]
  simp [dotProduct_comm]

theorem outer_psd (a : Fin r → ℝ) : (vecMulVec a a).PosSemidef := by
  simpa using posSemidef_vecMulVec_self_star a

theorem outer_trace (a : Fin r → ℝ) (B : Mt r) : (vecMulVec a a * B).trace = a ⬝ᵥ B *ᵥ a := by
  rw [Matrix.trace_mul_comm, mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

section Schedule
/-- The shrunken schedule of a grid, with one more step to the identity. -/
def shrunk (C : Clock r) (σ : ℝ) (N : ℕ) : ℕ → Mt r
  | 0 => 0
  | j + 1 => if j ≤ N then σ ^ 2 • C.S ((j:ℝ) / N) else 1

variable {C : Clock r} {σ : ℝ} {N : ℕ}

theorem shrunk_of {j : ℕ} (h : j ≤ N) : shrunk C σ N (j + 1) = σ ^ 2 • C.S ((j:ℝ) / N) := if_pos h
theorem shrunk_end : shrunk C σ N (N + 2) = 1 := if_neg (by omega)

theorem shrunk_last (hN : 0 < N) : shrunk C σ N (N + 2) - shrunk C σ N (N + 1) = (1 - σ ^ 2) • 1 := by
  rw [shrunk_end, shrunk_of le_rfl, frac_last hN, C.last, sub_smul, one_smul]

theorem shrunk_step (h0 : C.S 0 = 0) (k : ℕ) (hk : k < N + 1) : shrunk C σ N (k + 1) - shrunk C σ N k = σ ^ 2 • C.step N k := by
  cases k with
  | zero =>
    rw [shrunk_of (Nat.zero_le _)]
    simp [shrunk, Clock.step, h0]
  | succ k => rw [shrunk_of (by omega), shrunk_of (by omega), ← smul_sub]; rfl

theorem shrunk_schedule (h0 : C.S 0 = 0) (hN : 0 < N) (hσ : σ ^ 2 ≤ 1) : Schedule (N + 2) (shrunk C σ N) where
  zero := rfl
  one := shrunk_end
  mono j hj := by
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · rw [shrunk_step h0 j h]; exact (C.step_psd hN h).smul (sq_nonneg σ)
    · rw [shrunk_last hN]; exact PosSemidef.one.smul (sub_nonneg.mpr hσ)
end Schedule

variable (Δ : Simplex r) {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C (coin r) μ)

/-- The best predictions at the dates of a grid. -/
def forecast (D : Ω → Ev r) (N : ℕ) : ℕ → Ω → Ev r
  | 0 => 0
  | k + 1 => if k = 0 then 0 else μ[D | Y.F ((k:ℝ) / N)]

theorem forecast_meas (D : Ω → Ev r) (N k : ℕ) : Measurable[Y.known N k] (forecast Y D N k) := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
    rw [forecast]
    split_ifs
    · exact measurable_const
    · exact stronglyMeasurable_condExp.measurable

theorem forecast_last {D : Ω → Ev r} (hm : Measurable[Y.F 1] D) (hD : MemLp D 2 μ) {N : ℕ} (hN : 0 < N) : forecast Y D N (N + 1) = D := by
  rw [forecast, if_neg hN.ne', frac_last hN]
  exact condExp_of_stronglyMeasurable (Y.F.le 1) hm.stronglyMeasurable (hD.integrable one_le_two)

theorem forecast_L {D : Ω → Ev r} (hD : MemLp D 2 μ) (N k : ℕ) : MemLp (forecast Y D N k) 2 μ := by
  cases k with
  | zero => exact MemLp.zero
  | succ k =>
    rw [forecast]
    split_ifs
    · exact MemLp.zero
    · exact cond_memLp (Y.F.le _) hD

theorem forecast_err {v η : ℝ} {D : Ω → Ev r} (h0 : C.S 0 = 0) {N : ℕ} (h1 : Below (second μ D) (v • 1 + η • 1))
    (h2 : ∀ i : Fin N, Below (Y.res D (((i.1 + 1 : ℕ) : ℝ) / N)) (v • (1 - C.S (((i.1 + 1 : ℕ) : ℝ) / N)) + η • 1)) {k : ℕ} (hk : k < N) :
    Below (second μ (D - forecast Y D N (k + 1))) (v • (1 - C.S ((k:ℝ) / N)) + η • 1) := by
  rw [forecast]
  cases k with
  | zero => simpa [h0] using h1
  | succ k => rw [if_neg (Nat.succ_ne_zero k)]; exact h2 ⟨k, by omega⟩

/-- **The discrete experiment.** -/
theorem discrete (h0 : C.S 0 = 0) {u v η σ t t₀ : ℝ} (hu : 0 < u) (hv : v ≤ u ^ 2) (hσ : 0 < σ) (hσ1 : σ ^ 2 ≤ 1)
    (hη : σ ^ 2 * η ≤ u ^ 2 * ((1 - σ ^ 2) / 2)) (ht : t₀ ≤ σ * t) {N : ℕ} (hN : 0 < N)
    (hmesh : ∀ k < N, Below (C.S (((k + 1 : ℕ) : ℝ) / N) - C.S ((k:ℝ) / N)) (((1 - σ ^ 2) / 2) • 1)) {D : Ω → Ev r} (hD : Meets Y Δ t D)
    (h1 : Below (second μ D) (v • 1 + η • 1))
    (h2 : ∀ i : Fin N, Below (Y.res D (((i.1 + 1 : ℕ) : ℝ) / N)) (v • (1 - C.S (((i.1 + 1 : ℕ) : ℝ) / N)) + η • 1)) :
    ∃ E : Input r (N + 2) → Fin r → ℝ, Delayed (N + 2) (shrunk C σ N) (1 - shrunk C σ N 1) E ∧
      ∫⁻ p, ENNReal.ofReal (‖Δ.push t₀ (tint p.1) (toLp 2 (∑ j, p.2 j + u • E p))‖ ^ 2) ∂(inputs (N + 2) (shrunk C σ N)) ≤
        ENNReal.ofReal ((1 - σ ^ 2) * r) := by
  obtain ⟨hm, hL, hc⟩ := hD
  let P : Measure (Input r (N + 2)) := inputs (N + 2) (shrunk C σ N)
  let W : Walk (N + 1) (C.step N) (coin r) μ := Y.walk hN
  let W' : Walk (N + 1) (C.step N) (coin r) P := inWalk hσ (by omega) (shrunk_step h0) fun k hk => C.step_psd hN hk
  let w := forecast Y D N
  have hw (k) (_ : k ≤ N + 1) : Measurable[W.G k] (w k) := forecast_meas Y D N k
  obtain ⟨w', hw', hlaw⟩ := W.recast W' hw
  have hB := W.build_all hw
  have hB' := W'.build_all hw'
  have hwD : w (N + 1) = D := forecast_last Y hm hL hN
  -- integrals of controls
  have hLw (k) (hk : k ≤ N + 1) : MemLp (w' k) 2 P := by
    have h3 : MemLp (ct k) 2 (μ.map (W.build (N + 1) (N + 1 + 1) w)) := by
      rw [memLp_map_measure_iff (ct_cont k).aestronglyMeasurable hB.aemeasurable]
      exact (memLp_congr_ae (Eventually.of_forall fun ω => W.build_ct w hk ω)).mpr (forecast_L Y hL N k)
    rw [← hlaw, memLp_map_measure_iff (ct_cont k).aestronglyMeasurable hB'.aemeasurable] at h3
    exact (memLp_congr_ae (Eventually.of_forall fun ω => W'.build_ct w' hk ω)).mp h3
  have hsec (k) (hk : k ≤ N + 1) (a : Fin r → ℝ) : ∫ p, (a ⬝ᵥ (ofLp (w' (N + 1) p) - ofLp (w' k p))) ^ 2 ∂P =
      (vecMulVec a a * second μ (D - w k)).trace := by
    have hf : Continuous fun z : Rec (Ev (r + 1)) r (N + 1) => (a ⬝ᵥ (ofLp (ct (N + 1) z) - ofLp (ct k z))) ^ 2 := by
      have c1 := ct_cont (Θ := Ev (r + 1)) (r := r) (N := N + 1) (N + 1)
      have c2 := ct_cont (Θ := Ev (r + 1)) (r := r) (N := N + 1) k
      have c3 : Continuous fun x : Ev r => ofLp x := PiLp.continuous_ofLp 2 _
      unfold dotProduct
      have c4 := (c3.comp c1).sub (c3.comp c2)
      exact (continuous_finsetSum _ fun i _ => continuous_const.mul ((continuous_apply i).comp c4)).pow 2
    have h3 := integral_map (μ := μ) hB.aemeasurable (f := fun z => (a ⬝ᵥ (ofLp (ct (N + 1) z) - ofLp (ct k z))) ^ 2) hf.aestronglyMeasurable
    rw [← hlaw, integral_map hB'.aemeasurable hf.aestronglyMeasurable] at h3
    simp_rw [W.build_ct w le_rfl, W.build_ct w hk, W'.build_ct w' le_rfl, W'.build_ct w' hk, hwD] at h3
    rw [h3, ← dot_second (hL.sub (forecast_L Y hL N k))]
    rfl
  let E (p : Input r (N + 2)) : Fin r → ℝ := (σ / u) • ofLp (w' (N + 1) p)
  have hof : Measurable fun x : Ev r => ofLp x := (PiLp.continuous_ofLp 2 _).measurable
  have hofL {X : Input r (N + 2) → Ev r} (h : MemLp X 2 P) : MemLp (fun p => ofLp (X p)) 2 P :=
    (EuclideanSpace.equiv (Fin r) ℝ).toContinuousLinearMap.comp_memLp' h
  have hEm : Measurable E := by
    have h3 : Measurable fun x : Ev r => (σ / u) • ofLp x := hof.const_smul (σ / u)
    exact h3.comp ((hw' (N + 1) le_rfl).mono (W'.le _) le_rfl)
  have hEL : MemLp E 2 P := (hofL (hLw (N + 1) le_rfl)).const_smul (σ / u)
  have hs : 0 ≤ (σ / u) ^ 2 := sq_nonneg _
  have hs1 : (σ / u) ^ 2 * v ≤ σ ^ 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; exact mul_le_mul_of_nonneg_left hv (sq_nonneg σ)
  have hs2 : (σ / u) ^ 2 * η ≤ (1 - σ ^ 2) / 2 := by
    rw [div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; linarith
  -- the prediction from a control
  have hpred (k) (hk : k ≤ N + 1) (a : Fin r → ℝ) : ∫ p, (a ⬝ᵥ (E p - (σ / u) • ofLp (w' k p))) ^ 2 ∂P =
      (σ / u) ^ 2 * (vecMulVec a a * second μ (D - w k)).trace := by
    rw [← hsec k hk a, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [E]
    rw [← smul_sub, dotProduct_smul, smul_eq_mul, mul_pow]
  have hquad (a : Fin r → ℝ) : (vecMulVec a a * (1 : Mt r)).trace = a ⬝ᵥ (1 : Mt r) *ᵥ a := outer_trace a 1
  have hq0 (a : Fin r → ℝ) : 0 ≤ (vecMulVec a a * (1 : Mt r)).trace := by rw [Matrix.mul_one]; exact (outer_psd a).trace_nonneg
  have hzero (a : Fin r → ℝ) : ∫ p, (a ⬝ᵥ E p) ^ 2 ∂P ≤ a ⬝ᵥ (1 - shrunk C σ N 1) *ᵥ a := by
    have h3 := hpred 0 (Nat.zero_le _) a
    have hz : MeasurableSet {z : Rec (Ev (r + 1)) r (N + 1) | ct 0 z = 0} := (ct_cont 0).measurable (measurableSet_singleton 0)
    have h4 : w' 0 =ᵐ[P] 0 := by
      have h5 : ∀ᵐ z ∂(μ.map (W.build (N + 1) (N + 1 + 1) w)), ct 0 z = 0 := by
        rw [ae_map_iff hB.aemeasurable hz]
        exact Eventually.of_forall fun ω => W.build_ct w (Nat.zero_le _) ω
      rw [← hlaw, ae_map_iff hB'.aemeasurable hz] at h5
      filter_upwards [h5] with p hp
      rwa [W'.build_ct w' (Nat.zero_le _)] at hp
    have h6 : ∫ p, (a ⬝ᵥ (E p - (σ / u) • ofLp (w' 0 p))) ^ 2 ∂P = ∫ p, (a ⬝ᵥ E p) ^ 2 ∂P := by
      refine integral_congr_ae ?_
      filter_upwards [h4] with p hp
      rw [hp]; simp
    rw [← h6, h3]
    have h7 : second μ (D - w 0) = second μ D := by show second μ (D - 0) = _; rw [sub_zero]
    have h8 := mul_le_mul_of_nonneg_left (h1 _ (outer_psd a)) hs
    have h9 : shrunk C σ N 1 = 0 := by rw [shrunk_of (Nat.zero_le N)]; simp [h0]
    rw [h7, h9, sub_zero, ← hquad]
    refine h8.trans ?_
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_right hs1 (hq0 a), mul_le_mul_of_nonneg_right hs2 (hq0 a), mul_nonneg (sub_nonneg.mpr hσ1) (hq0 a)]
  refine ⟨E, ⟨hEm, hEL, hzero, fun j hj a => ?_⟩, ?_⟩
  · cases j with
    | zero =>
      refine Access.delay_of_predictor (Access.before_le _ _ _) hEL (G := 0) MemLp.zero stronglyMeasurable_zero a ?_
      simpa using hzero a
    | succ k =>
      have hk : k + 1 ≤ N + 1 := by omega
      have hpm : Measurable fun x : Ev r => (σ / u) • ofLp x := hof.const_smul (σ / u)
      refine Access.delay_of_predictor (Access.before_le _ _ _) hEL (G := fun p => (σ / u) • ofLp (w' (k + 1) p)) ((hofL (hLw _ hk)).const_smul (σ / u))
        (hpm.comp (hw' (k + 1) hk)).stronglyMeasurable a ?_
      rw [hpred (k + 1) hk a, ← outer_trace]
      rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_of_succ_le hk) with h3 | rfl
      · have h4 := mul_le_mul_of_nonneg_left (forecast_err Y h0 h1 h2 h3 _ (outer_psd a)) hs
        refine h4.trans ?_
        rw [shrunk_of (Nat.succ_le_of_lt h3)]
        have h5 := hmesh k h3 _ (outer_psd a)
        have h6 := trace_mul_nonneg (outer_psd a) (C.mono ((k:ℝ) / N) 1 (frac_mem hN h3.le).1 (frac_mem hN h3.le).2 le_rfl)
        rw [C.last] at h6
        have h7 := trace_mul_nonneg (outer_psd a) (C.mono _ _ (frac_mem hN h3.le).1 (frac_mono N (Nat.le_succ k)) (frac_mem hN h3).2)
        simp only [Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul] at h5 h6 h7 ⊢
        have a1 := mul_le_mul_of_nonneg_right hs1 h6
        have a2 := mul_le_mul_of_nonneg_right hs2 (hq0 a)
        have a3 := mul_le_mul_of_nonneg_right hσ1 h7
        nlinarith
      · have h4 : w (k + 1) = D := hwD
        rw [h4, sub_self, shrunk_end, sub_self]
        have : second μ (0 : Ω → Ev r) = 0 := by ext i j; simp [second]
        rw [this]; simp
  · -- the output
    have hcone : ∀ᵐ p ∂P, W'.sum p + w' (N + 1) p ∈ Δ.cone (tint p.1) t := by
      have hset : MeasurableSet {z : Rec (Ev (r + 1)) r (N + 1) | total z + ct (N + 1) z ∈ Δ.cone (lab z.1) t} := by
        have e : {z : Rec (Ev (r + 1)) r (N + 1) | total z + ct (N + 1) z ∈ Δ.cone (lab z.1) t} =
            ⋃ l, ((fun z : Rec (Ev (r + 1)) r (N + 1) => lab z.1) ⁻¹' {l} ∩ (fun z => total z + ct (N + 1) z) ⁻¹' Δ.cone l t) := by
          ext z; simp
        rw [e]
        exact MeasurableSet.iUnion fun l => ((lab_meas.comp measurable_fst) (measurableSet_singleton l)).inter
          ((total_cont.add (ct_cont _)).measurable (Δ.cone_closed l t).measurableSet)
      have h3 : ∀ᵐ z ∂(μ.map (W.build (N + 1) (N + 1 + 1) w)), total z + ct (N + 1) z ∈ Δ.cone (lab z.1) t := by
        rw [ae_map_iff hB.aemeasurable hset]
        filter_upwards [hc] with ω hω
        rw [W.total_build, W.build_ct w le_rfl, hwD, Y.walk_sum hN]
        exact hω
      rw [← hlaw, ae_map_iff hB'.aemeasurable hset] at h3
      filter_upwards [h3] with p hp
      rw [W'.total_build, W'.build_ct w' le_rfl] at hp
      exact hp
    have hlast : ∫⁻ p, ENNReal.ofReal (p.2 (Fin.last (N + 1)) ⬝ᵥ p.2 (Fin.last (N + 1))) ∂P = ENNReal.ofReal ((1 - σ ^ 2) * r) := by
      have h3 : P.map (fun p => p.2 (Fin.last (N + 1))) = gauss ((1 - σ ^ 2) • (1 : Mt r)) := by
        have := inputs_inc (S := shrunk C σ N) (Fin.last (N + 1))
        rw [Fin.val_last, shrunk_last hN] at this
        exact this
      have h4 : ((1 - σ ^ 2) • (1 : Mt r)).PosSemidef := PosSemidef.one.smul (sub_nonneg.mpr hσ1)
      have h5 := Access.gauss_len h4
      have hsq (x : Fin r → ℝ) : x ⬝ᵥ x = ∑ i, x i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
      have h6 : Integrable (fun x : Fin r → ℝ => x ⬝ᵥ x) (gauss ((1 - σ ^ 2) • (1 : Mt r))) := by
        simp_rw [hsq]
        exact integrable_finsetSum _ fun i _ => (memLp_pi_iff.1 (Access.gauss_memLp _) i).integrable_sq
      have h7 : Measurable fun x : Fin r → ℝ => ENNReal.ofReal (x ⬝ᵥ x) := by unfold dotProduct; fun_prop
      rw [← lintegral_map (f := fun x : Fin r → ℝ => ENNReal.ofReal (x ⬝ᵥ x)) h7 ((measurable_pi_apply _).comp measurable_snd), h3,
        ← ofReal_integral_eq_lintegral_ofReal h6 (Eventually.of_forall fun x => (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i) : 0 ≤ x ⬝ᵥ x)), h5]
      simp
    rw [← hlast]
    refine lintegral_mono_ae ?_
    filter_upwards [hcone] with p hp
    refine ENNReal.ofReal_le_ofReal ?_
    have e1 : (toLp 2 (∑ j, p.2 j + u • E p) : Ev r) = σ • (W'.sum p + w' (N + 1) p) + toLp 2 (p.2 (Fin.last (N + 1))) := by
      have a1 : W'.sum p = σ⁻¹ • ∑ j : Fin (N + 1), (toLp 2 (p.2 j.castSucc) : Ev r) := by
        rw [Walk.sum, Finset.sum_range, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        exact dif_pos (show j.1 < N + 2 by omega)
      have a2 : u • E p = σ • ofLp (w' (N + 1) p) := by simp only [E]; rw [smul_smul, mul_div_cancel₀ _ hu.ne']
      rw [a1, a2, Fin.sum_univ_castSucc, smul_add, smul_smul, mul_inv_cancel₀ hσ.ne', one_smul, WithLp.toLp_add, WithLp.toLp_add, WithLp.toLp_sum]
      rw [WithLp.toLp_smul, WithLp.toLp_ofLp]
      abel
    have h3 : σ • (W'.sum p + w' (N + 1) p) ∈ Δ.cone (tint p.1) t₀ := fun j hj => by
      rw [real_inner_smul_left]; exact ht.trans (mul_le_mul_of_nonneg_left (hp j hj) hσ.le)
    have h4 := Δ.push_least h3 (toLp 2 (∑ j, p.2 j + u • E p))
    have h5 : ‖σ • (W'.sum p + w' (N + 1) p) - toLp 2 (∑ j, p.2 j + u • E p)‖ ^ 2 = p.2 (Fin.last (N + 1)) ⬝ᵥ p.2 (Fin.last (N + 1)) := by
      rw [e1, sub_add_cancel_left, norm_neg, EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]
    rw [h5] at h4
    linarith [sq_nonneg ‖σ • (W'.sum p + w' (N + 1) p) - Δ.near t₀ (tint p.1) (toLp 2 (∑ j, p.2 j + u • E p))‖]
theorem below_small {A : Mt r} (hA : A.PosSemidef) {ε : ℝ} (h : A.trace ≤ ε / (r ^ 2 + 1)) (hε : 0 ≤ ε) : Below A (ε • 1) := fun M hM => by
  have h1 := (le_abs_self _).trans (trace_small hM (E := A) fun a b => (entry_le hA a b).trans h)
  rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ hM.trace_nonneg)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- **Below the threshold the published prediction problem has displacements that almost meet the margin.** -/
theorem reach (hr : 0 < r) (Z : Paths r) {u t₀ : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t₀ < u ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (S : ℕ → Mt r) (E : Input r (m + 1) → Fin r → ℝ), Schedule (m + 1) S ∧ Delayed (m + 1) S (1 - S 1) E ∧
      ∫⁻ p, ENNReal.ofReal (‖Δ.push t₀ (tint p.1) (toLp 2 (∑ j, p.2 j + u • E p))‖ ^ 2) ∂(inputs (m + 1) S) ≤ ENNReal.ofReal ε := by
  obtain ⟨t, ht, ht1⟩ : ∃ t, t₀ < t ∧ deltaRes Δ hr Z t < u ^ 2 := by
    have h1 : ∀ᶠ t in 𝓝[>] t₀, deltaRes Δ hr Z t < u ^ 2 :=
      nhdsWithin_le_nhds ((deltaRes_curve Δ hr Z).1.continuousAt.eventually (gt_mem_nhds h))
    obtain ⟨t, a, b⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨t, b, a⟩
  obtain ⟨σ, hσ, hσ1, h2, h3⟩ : ∃ σ : ℝ, 0 < σ ∧ σ < 1 ∧ t₀ ≤ σ * t ∧ (1 - σ ^ 2) * r ≤ ε := by
    have c1 : Continuous fun σ : ℝ => σ * t := by fun_prop
    have c2 : Continuous fun σ : ℝ => (1 - σ ^ 2) * (r:ℝ) := by fun_prop
    have h1 : ∀ᶠ σ in 𝓝[<] (1:ℝ), t₀ < σ * t := nhdsWithin_le_nhds (c1.continuousAt.eventually (lt_mem_nhds (by simpa using ht)))
    have h2 : ∀ᶠ σ in 𝓝[<] (1:ℝ), (1 - σ ^ 2) * (r:ℝ) < ε := nhdsWithin_le_nhds (c2.continuousAt.eventually (gt_mem_nhds (by simpa using hε)))
    have h3 : ∀ᶠ σ in 𝓝[<] (1:ℝ), 0 < σ := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
    obtain ⟨σ, ⟨⟨a, b⟩, c⟩, d⟩ := (((h1.and h2).and h3).and self_mem_nhdsWithin).exists
    exact ⟨σ, c, d, a.le, b.le⟩
  have hs : σ ^ 2 < 1 := by nlinarith
  have hs' : 0 < (1 - σ ^ 2) / 2 := by linarith
  obtain ⟨C, hC⟩ := res_balanced Δ hr Z ht1
  obtain ⟨N, hN, hmesh⟩ := clock_small C.1 (show 0 < (1 - σ ^ 2) / 2 / (r ^ 2 + 1) by positivity)
  obtain ⟨D, hD, hD1, hD2⟩ := hC (s := fun i : Fin N => ((i.1 + 1 : ℕ) : ℝ) / N)
    (fun i => ⟨by positivity, (frac_mem hN (Nat.succ_le_of_lt i.2)).2⟩) (u ^ 2 * ((1 - σ ^ 2) / 2)) (by positivity)
  obtain ⟨E, hE, hE1⟩ := discrete Δ (Z.flow C) C.2 (v := u ^ 2) hu le_rfl hσ hs.le
    (mul_le_of_le_one_left (by positivity) hs.le) h2 hN
    (fun k hk => below_small (C.1.mono _ _ (frac_mem hN hk.le).1 (frac_mono N (Nat.le_succ k)) (frac_mem hN hk).2) (hmesh N le_rfl k hk) hs'.le) hD hD1 hD2
  exact ⟨N + 1, shrunk C.1 σ N, E, shrunk_schedule C.2 hN hs.le, hE, hE1.trans (ENNReal.ofReal_le_ofReal h3)⟩
end Multi
#print axioms Multi.reach
