import Halt
/-! The second half of a path is itself a path. If little covariance is left for it, it can be
stopped at a small sphere at small cost, whatever the price. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- The clock of the second half, normalized. -/
def halfClock (C : Clock r) {η : ℝ} (hη : 0 < η) (hC : C.S (1 / 2) = (1 - η) • (1 : Mt r)) : Clock r where
  S s := η⁻¹ • (C.S (1 / 2 + s / 2) - C.S (1 / 2))
  root := by
    have e : (1:ℝ) / 2 + 0 / 2 = 1 / 2 := by norm_num
    simp only [e, sub_self, smul_zero]; exact PosSemidef.zero
  last := by
    have e : (1:ℝ) / 2 + 1 / 2 = 1 := by norm_num
    have h : (1 : Mt r) - (1 - η) • (1 : Mt r) = η • 1 := by module
    rw [e, C.last, hC, h, smul_smul, inv_mul_cancel₀ hη.ne', one_smul]
  mono s t h0 h h1 := by
    have h2 := C.mono (1 / 2 + s / 2) (1 / 2 + t / 2) (by linarith) (by linarith) (by linarith)
    have e : η⁻¹ • (C.S (1 / 2 + t / 2) - C.S (1 / 2)) - η⁻¹ • (C.S (1 / 2 + s / 2) - C.S (1 / 2)) =
        η⁻¹ • (C.S (1 / 2 + t / 2) - C.S (1 / 2 + s / 2)) := by module
    rw [e]; exact h2.smul (inv_nonneg.mpr hη.le)
  cont := by
    refine ((C.cont.comp (f := fun s : ℝ => 1 / 2 + s / 2) (by fun_prop) fun s hs => ?_).sub continuousOn_const).const_smul η⁻¹
    exact ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The prices of the second half. -/
def halfPrice (P : Price r) : Price r where
  K s := P.K (1 / 2 + s / 2)
  pos := P.posd (by norm_num) (by norm_num)
  mono s t h0 h h1 := P.mono _ _ (by linarith) (by linarith) (by linarith)
  cont := P.cont.comp (f := fun s : ℝ => 1 / 2 + s / 2) (by fun_prop) fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩

variable {C : Clock r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C ρ μ) (P : Price r) {η : ℝ} (hη : 0 < η) (hC : C.S (1 / 2) = (1 - η) • (1 : Mt r))

/-- The second half of a flow. -/
def halfFlow : Flow (halfClock C hη hC) ρ μ where
  F := { seq := fun s => Y.F (1 / 2 + s / 2), mono' := fun s t h => Y.F.mono (by linarith), le' := fun s => Y.F.le _ }
  B s ω := (Real.sqrt η)⁻¹ • (Y.B (1 / 2 + s / 2) ω - Y.B (1 / 2) ω)
  mark := Y.mark
  seed := Y.seed
  adapted t h0 h1 := by
    have h2 : Measurable[Y.F (1 / 2 + t / 2)] (Y.B (1 / 2)) := (Y.adapted (1 / 2) (by norm_num) (by norm_num)).mono (Y.F.mono (by linarith)) le_rfl
    exact ((Y.adapted _ (by linarith) (by linarith)).sub h2).const_smul (Real.sqrt η)⁻¹
  start_law := by
    have e : (1:ℝ) / 2 + 0 / 2 = 1 / 2 := by norm_num
    have h : (halfClock C hη hC).S 0 = 0 := by simp only [halfClock, e, sub_self, smul_zero]
    rw [h, gau_zero]
    simp only [e, sub_self, smul_zero]
    rw [Measure.map_const, measure_univ, one_smul]
  start_indep := by
    have e : (1:ℝ) / 2 + 0 / 2 = 1 / 2 := by norm_num
    simp only [e, sub_self, smul_zero]
    exact indepFun_const_left _ _
  law s t h0 h h1 := by
    have h2 := Y.law (1 / 2 + s / 2) (1 / 2 + t / 2) (by linarith) (by linarith) (by linarith)
    have hp := C.mono (1 / 2 + s / 2) (1 / 2 + t / 2) (by linarith) (by linarith) (by linarith)
    let T : Mt r := (Real.sqrt η)⁻¹ • 1
    have hT : T.IsHermitian := by
      simp only [T]; rw [IsHermitian, conjTranspose_smul, conjTranspose_one]; simp
    have e : ((fun ω => (Real.sqrt η)⁻¹ • (Y.B (1 / 2 + t / 2) ω - Y.B (1 / 2) ω)) - fun ω => (Real.sqrt η)⁻¹ • (Y.B (1 / 2 + s / 2) ω - Y.B (1 / 2) ω)) =
        act T ∘ (Y.B (1 / 2 + t / 2) - Y.B (1 / 2 + s / 2)) := by
      funext ω
      have h3 : act T (Y.B (1 / 2 + t / 2) ω - Y.B (1 / 2 + s / 2) ω) = (Real.sqrt η)⁻¹ • (Y.B (1 / 2 + t / 2) ω - Y.B (1 / 2 + s / 2) ω) := by
        simp only [T]; rw [act_smul]; simp [act]
      simp only [Function.comp_apply, Pi.sub_apply]
      rw [h3, ← smul_sub]; congr 1; abel
    have hm : Measurable (Y.B (1 / 2 + t / 2) - Y.B (1 / 2 + s / 2)) := (B_meas Y (by linarith) (by linarith)).sub (B_meas Y (by linarith) (by linarith))
    rw [e, ← Measure.map_map (act T).continuous.measurable hm, h2, gau_map hp hT]
    congr 1
    simp only [T, halfClock]
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, ← mul_inv, Real.mul_self_sqrt hη.le]
    module
  indep s t h0 h h1 := by
    have h2 := Y.indep (1 / 2 + s / 2) (1 / 2 + t / 2) (by linarith) (by linarith) (by linarith)
    refine indep_of_indep_of_le_left h2 ?_
    have e : ((fun ω => (Real.sqrt η)⁻¹ • (Y.B (1 / 2 + t / 2) ω - Y.B (1 / 2) ω)) - fun ω => (Real.sqrt η)⁻¹ • (Y.B (1 / 2 + s / 2) ω - Y.B (1 / 2) ω)) =
        (fun x : Ev r => (Real.sqrt η)⁻¹ • x) ∘ (Y.B (1 / 2 + t / 2) - Y.B (1 / 2 + s / 2)) := by
      funext ω
      simp only [Function.comp_apply, Pi.sub_apply]
      rw [← smul_sub]; congr 1; abel
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (Measurable.comap_le (by fun_prop))
  mark_meas := Y.mark_meas.mono (Y.F.mono (by norm_num)) le_rfl
  mark_law := Y.mark_law
  seed_meas := Y.seed_meas.mono (Y.F.mono (by norm_num)) le_rfl
  seed_law := Y.seed_law
  seed_indep := Y.seed_indep

theorem half_frac (n j : ℕ) (hn : 0 < n) : (((n + j : ℕ) : ℝ)) / ((n + n : ℕ) : ℝ) = 1 / 2 + ((j:ℝ) / n) / 2 := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  push_cast; field_simp; ring

/-- Prices spent in the first half are at most paid at the start of the second. -/
theorem half_cost {D : Ω → Ev r} (hD : MemLp D 2 μ) : Y.cost P D ≤ (halfFlow Y hη hC).cost (halfPrice P) D := by
  refine le_ciInf fun k => ?_
  set n := k + 1 with hn
  have hn0 : 0 < n := Nat.succ_pos k
  refine (Y.cost_le_grid P hD (n := n + n) (by omega)).trans ?_
  rw [Y.grid_split, (halfFlow Y hη hC).grid_split, Finset.sum_range_add, ← add_assoc]
  have h0 : ((n:ℕ):ℝ) / ((n + n : ℕ):ℝ) = 1 / 2 := by have := half_frac n 0 hn0; simpa using this
  refine add_le_add ?_ (Finset.sum_le_sum fun j _ => le_of_eq ?_)
  · have h1 : ∑ j ∈ Finset.range n, ((P.K (((j + 1 : ℕ) : ℝ) / ((n + n : ℕ):ℝ)) - P.K ((j:ℝ) / ((n + n : ℕ):ℝ))) * Y.res D ((j:ℝ) / ((n + n : ℕ):ℝ))).trace ≤
        ∑ j ∈ Finset.range n, ((P.K (((j + 1 : ℕ) : ℝ) / ((n + n : ℕ):ℝ)) * second μ D).trace - (P.K ((j:ℝ) / ((n + n : ℕ):ℝ)) * second μ D).trace) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [← Matrix.trace_sub, ← Matrix.sub_mul]
      exact res_le (Y.F.le _) hD (P.mono _ _ (frac_mem (by omega) (by omega)).1 (frac_mono _ (Nat.le_succ j)) (frac_mem (by omega) (by omega)).2)
    rw [Finset.sum_range_sub (fun j : ℕ => (P.K ((j:ℝ) / ((n + n : ℕ):ℝ)) * second μ D).trace)] at h1
    rw [h0, Nat.cast_zero, zero_div] at h1
    have h2 : (halfPrice P).K 0 = P.K (1 / 2) := by simp only [halfPrice]; norm_num
    rw [h2]
    linarith
  · have h1 := half_frac n j hn0
    have h2 := half_frac n (j + 1) hn0
    rw [← add_assoc] at h2
    rw [h1, h2]; rfl

include Y in
/-- The budget of the second half is part of the whole budget. -/
theorem half_budget (hη1 : η ≤ 1) : η * budget (halfClock C hη hC) (halfPrice P) ≤ budget C P := by
  have hlim : Tendsto (fun n : ℕ => budGrid C P (n + n)) atTop (𝓝 (budget C P)) :=
    (budGrid_tendsto Y P).comp (tendsto_atTop_mono (fun n => Nat.le_add_right n n) tendsto_id)
  refine ge_of_tendsto hlim ?_
  filter_upwards [eventually_gt_atTop 0] with n hn0
  refine (mul_le_mul_of_nonneg_left (budget_le_grid (C := halfClock C hη hC) (halfPrice P) hn0) hη.le).trans ?_
  have h0 : ((n:ℕ):ℝ) / ((n + n : ℕ):ℝ) = 1 / 2 := by have := half_frac n 0 hn0; simpa using this
  rw [budGrid, budGrid, Finset.sum_range_add, mul_add, ← add_assoc]
  have htr {A B M : Mt r} (hM : M.PosSemidef) (h : (B - A).PosSemidef) : (M * A).trace ≤ (M * B).trace := by
    have := trace_mul_nonneg hM h
    rw [Matrix.mul_sub, Matrix.trace_sub] at this; linarith
  refine add_le_add ?_ (le_of_eq ?_)
  · have h1 : ∑ j ∈ Finset.range n, (η * (P.K (((j + 1 : ℕ) : ℝ) / ((n + n : ℕ):ℝ)) * 1).trace - η * (P.K ((j:ℝ) / ((n + n : ℕ):ℝ)) * 1).trace) ≤
        ∑ j ∈ Finset.range n, ((P.K (((j + 1 : ℕ) : ℝ) / ((n + n : ℕ):ℝ)) - P.K ((j:ℝ) / ((n + n : ℕ):ℝ))) * (1 - C.S ((j:ℝ) / ((n + n : ℕ):ℝ)))).trace := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      have h2 : (j:ℝ) / ((n + n : ℕ):ℝ) ≤ 1 / 2 := by rw [← h0]; exact frac_mono _ hj'.le
      have h3 := C.mono _ _ (frac_mem (n := n + n) (k := j) (by omega) (by omega)).1 h2 (by norm_num)
      rw [hC] at h3
      rw [← mul_sub, ← Matrix.trace_sub, ← Matrix.sub_mul, ← smul_eq_mul, ← Matrix.trace_smul, ← Matrix.mul_smul]
      refine htr (P.mono _ _ (frac_mem (by omega) (by omega)).1 (frac_mono _ (Nat.le_succ j)) (frac_mem (by omega) (by omega)).2) ?_
      have e : (1 : Mt r) - C.S ((j:ℝ) / ((n + n : ℕ):ℝ)) - η • 1 = (1 - η) • (1 : Mt r) - C.S ((j:ℝ) / ((n + n : ℕ):ℝ)) := by module
      rw [e]; exact h3
    rw [Finset.sum_range_sub (fun j : ℕ => η * (P.K ((j:ℝ) / ((n + n : ℕ):ℝ)) * 1).trace), h0, Nat.cast_zero, zero_div] at h1
    have h2 : (halfPrice P).K 0 = P.K (1 / 2) := by simp only [halfPrice]; norm_num
    have h3 : 0 ≤ (P.K 0 * 1).trace := by rw [Matrix.mul_one]; exact P.pos.posSemidef.trace_nonneg
    rw [h2]
    nlinarith
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := half_frac n j hn0
    have h2 := half_frac n (j + 1) hn0
    rw [← add_assoc] at h2
    rw [h1, h2]
    have e : (1 : Mt r) - C.S (1 / 2 + (j:ℝ) / n / 2) = η • (1 - (halfClock C hη hC).S ((j:ℝ) / n)) := by
      simp only [halfClock]
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hη.ne', hC]; module
    rw [e, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]; rfl

include hη hC in
/-- **The end of a path can be frozen at small cost.** The bound does not depend on the price. -/
theorem late_halt (hη1 : η ≤ 1) {q : ℝ} (hq : 0 < q) {ε : ℝ} (hε : 0 < ε) : ∃ E : Ω → Ev r, Measurable[Y.F 1] E ∧ MemLp E 2 μ ∧
    (∀ ω, ‖(Y.B 1 ω - Y.B (1 / 2) ω) + E ω‖ ≤ q) ∧ size Y P E ≤ Real.sqrt (r * η / q ^ 2 * budget C P) + ε := by
  have hs : 0 < Real.sqrt η := Real.sqrt_pos.mpr hη
  have hss := Real.sq_sqrt hη.le
  have h00 : (halfClock C hη hC).S 0 = 0 := by
    have e : (1:ℝ) / 2 + 0 / 2 = 1 / 2 := by norm_num
    simp only [halfClock, e, sub_self, smul_zero]
  obtain ⟨D, h1, h2, h3, h4⟩ := halt (halfFlow Y hη hC) (halfPrice P) h00 (q := q / Real.sqrt η) (by positivity) (ε := ε / Real.sqrt η) (by positivity)
  have e1 : (1:ℝ) / 2 + 1 / 2 = 1 := by norm_num
  have h1' : Measurable[Y.F 1] D := by
    have h : Measurable[Y.F (1 / 2 + 1 / 2)] D := h1
    rwa [e1] at h
  refine ⟨Real.sqrt η • D, h1'.const_smul (Real.sqrt η), h2.const_smul _, fun ω => ?_, ?_⟩
  · have h5 := h3 ω
    have h6 : (Y.B 1 ω - Y.B (1 / 2) ω) + (Real.sqrt η • D) ω = Real.sqrt η • ((halfFlow Y hη hC).B 1 ω + D ω) := by
      simp only [halfFlow, e1, Pi.smul_apply]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
    rw [h6, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
    calc _ ≤ Real.sqrt η * (q / Real.sqrt η) := mul_le_mul_of_nonneg_left h5 hs.le
      _ = q := by field_simp
  · rw [size_smul Y P h2, abs_of_pos hs]
    have h5 : size Y P D ≤ size (halfFlow Y hη hC) (halfPrice P) D := Real.sqrt_le_sqrt (half_cost Y P hη hC h2)
    refine (mul_le_mul_of_nonneg_left (h5.trans h4) hs.le).trans ?_
    rw [mul_add, mul_div_cancel₀ _ hs.ne']
    refine add_le_add ?_ le_rfl
    rw [← Real.sqrt_mul hη.le]
    refine Real.sqrt_le_sqrt ?_
    have h6 := half_budget Y P hη hC hη1
    calc η * (r / (q / Real.sqrt η) ^ 2 * budget (halfClock C hη hC) (halfPrice P)) =
          r * η / q ^ 2 * (η * budget (halfClock C hη hC) (halfPrice P)) := by
          rw [div_pow, hss]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h6 (by positivity)
end Multi
#print axioms Multi.late_halt
