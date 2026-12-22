import Separate
/-! One displacement for all prices. If for every price some displacement that meets the margin
costs less than `v` times the budget, one displacement satisfies the bounds of the restricted
experiment at finitely many dates, up to any error. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

theorem second_symm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (D : Ω → Ev r) : (second μ D).IsHermitian := by
  ext i j
  simp only [second, conjTranspose_apply, Matrix.of_apply, star_trivial]
  exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)

theorem blend_sq {M : Mt r} (hM : M.PosSemidef) (x y : Ev r) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    ⟪(1 - q) • x + q • y, act M ((1 - q) • x + q • y)⟫ ≤ (1 - q) * ⟪x, act M x⟫ + q * ⟪y, act M y⟫ := by
  have h := act_nonneg hM (x - y)
  have e : ⟪y, act M x⟫ = ⟪x, act M y⟫ := by rw [← act_symm hM.1, real_inner_comm]
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, e] at h ⊢
  nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1), mul_nonneg (mul_nonneg h0 (sub_nonneg.mpr h1)) h]

theorem second_blend {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {D E : Ω → Ev r} (hD : MemLp D 2 μ) (hE : MemLp E 2 μ)
    {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) : Below (second μ ((1 - q) • D + q • E)) ((1 - q) • second μ D + q • second μ E) := by
  intro M hM
  have hL : MemLp ((1 - q) • D + q • E) 2 μ := (hD.const_smul _).add (hE.const_smul _)
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_second hL, trace_second hD,
    trace_second hE, smul_eq_mul, smul_eq_mul, ← integral_const_mul, ← integral_const_mul]
  have i1 := (ip_int hD (MemLp.act' hD M)).const_mul (1 - q)
  have i2 := (ip_int hE (MemLp.act' hE M)).const_mul q
  rw [← integral_add i1 i2]
  exact integral_mono (ip_int hL (MemLp.act' hL M)) (i1.add i2) fun ω => blend_sq hM _ _ h0 h1

variable {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C (coin r) μ) (Δ : Simplex r)

theorem res_blend {D E : Ω → Ev r} (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (s : ℝ) :
    Below (Y.res ((1 - q) • D + q • E) s) ((1 - q) • Y.res D s + q • Y.res E s) := by
  have e : ((1 - q) • D + q • E) - μ[(1 - q) • D + q • E | Y.F s] =ᵐ[μ] (1 - q) • (D - μ[D | Y.F s]) + q • (E - μ[E | Y.F s]) := by
    have i1 := (hD.integrable one_le_two).smul (1 - q)
    have i2 := (hE.integrable one_le_two).smul q
    filter_upwards [condExp_add i1 i2 (Y.F s), condExp_smul (μ := μ) (1 - q) D (Y.F s), condExp_smul (μ := μ) q E (Y.F s)] with ω a1 a2 a3
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at a1 a2 a3 ⊢
    rw [a1, a2, a3]; module
  rw [Flow.res, second_congr e]
  exact second_blend (res_memLp (Y.F.le s) hD) (res_memLp (Y.F.le s) hE) h0 h1

theorem meets_blend {t : ℝ} {D E : Ω → Ev r} (hD : Meets Y Δ t D) (hE : Meets Y Δ t E) {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) :
    Meets Y Δ t ((1 - q) • D + q • E) := by
  obtain ⟨a1, a2, a3⟩ := hD
  obtain ⟨b1, b2, b3⟩ := hE
  refine ⟨(a1.const_smul _).add (b1.const_smul _), (a2.const_smul _).add (b2.const_smul _), ?_⟩
  filter_upwards [a3, b3] with ω h2 h3
  have h4 := Δ.cone_blend h0 h1 h2 h3
  rw [show (1 - q) * t + q * t = t by ring] at h4
  convert! h4 using 1
  show Y.B 1 ω + ((1 - q) • D ω + q • E ω) = _
  module

section Steps
variable {N : ℕ} {s : Fin N → ℝ} {h : ℝ} (hh : 0 < h) (hs : ∀ i, h ≤ s i) {A : Mt r} (hA : A.PosDef) {V : Fin N → Mt r} (hV : ∀ i, (V i).PosSemidef)

/-- A price that starts at `A` and grows by `V i` shortly before the date `s i`. -/
def jumps : Price r where
  K x := A + ∑ i, rise (s i - h) (s i) x • V i
  pos := by
    have : ∑ i, rise (s i - h) (s i) 0 • V i = 0 := Finset.sum_eq_zero fun i _ => by
      rw [rise_low (by linarith) (by linarith [hs i]), zero_smul]
    rw [this, add_zero]; exact hA
  mono x y _ hxy _ := by
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    refine Matrix.posSemidef_sum _ fun i _ => ?_
    rw [← sub_smul]
    exact (hV i).smul (sub_nonneg.mpr (rise_mono (by linarith) hxy))
  cont := by
    have h1 (i : Fin N) : Continuous fun x : ℝ => rise (s i - h) (s i) x • V i :=
      (part_continuous.comp ((continuous_id.sub continuous_const).div_const _)).smul continuous_const
    exact (continuous_const.add (continuous_finsetSum _ fun i _ => h1 i)).continuousOn

theorem jumps_step (x y : ℝ) (R : Mt r) : (((jumps hh hs hA hV).K y - (jumps hh hs hA hV).K x) * R).trace =
    ∑ i, (rise (s i - h) (s i) y - rise (s i - h) (s i) x) * (V i * R).trace := by
  have e : (jumps hh hs hA hV).K y - (jumps hh hs hA hV).K x = ∑ i, (rise (s i - h) (s i) y - rise (s i - h) (s i) x) • V i := by
    show A + _ - (A + _) = _
    rw [add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => (sub_smul _ _ _).symm
  rw [e, Finset.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem jumps_zero : (jumps hh hs hA hV).K 0 = A := by
  show A + _ = A
  rw [Finset.sum_eq_zero fun i _ => ?_, add_zero]
  rw [rise_low (by linarith) (by linarith [hs i]), zero_smul]

theorem jumps_cost (h1 : ∀ i, s i ≤ 1) {D : Ω → Ev r} (hD : MemLp D 2 μ) :
    (A * second μ D).trace + ∑ i, (V i * Y.res D (s i)).trace ≤ Y.cost (jumps hh hs hA hV) D := by
  refine le_ciInf fun m => ?_
  have hn : 0 < m + 1 := Nat.succ_pos m
  rw [Y.grid_split, jumps_zero]
  refine add_le_add le_rfl ?_
  simp_rw [jumps_step]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have h2 := rise_sum (n := m + 1) (show 0 ≤ s i - h by linarith [hs i]) (show s i - h < s i by linarith) (h1 i) hn
  rw [← one_mul (V i * Y.res D (s i)).trace, ← h2, Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  have h3 := rise_mono (show s i - h < s i by linarith) (frac_mono (m + 1) (Nat.le_succ j))
  rcases le_total ((j:ℝ) / ((m + 1 : ℕ) : ℝ)) (s i) with h4 | h4
  · exact mul_le_mul_of_nonneg_left (Y.res_anti hD (hV i) h4) (sub_nonneg.mpr h3)
  · rw [rise_high (by linarith) h4, rise_high (by linarith) (h4.trans (frac_mono (m + 1) (Nat.le_succ j)))]
    simp

theorem jumps_budget (h1 : ∀ i, s i ≤ 1) (h2 : ∀ i, 2 * h ≤ s i) :
    budget C (jumps hh hs hA hV) ≤ A.trace + ∑ i, (V i * (1 - C.S (s i - 2 * h))).trace := by
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / h)
  have hm0 : (0:ℝ) < m := (one_div_pos.mpr hh).trans hm
  have hn : 0 < m := by exact_mod_cast hm0
  have hmh : 1 / (m:ℝ) ≤ h := by rw [div_le_iff₀ hm0]; rw [div_lt_iff₀ hh] at hm; linarith
  refine (budget_le_grid _ hn).trans ?_
  rw [budGrid, jumps_zero, Matrix.mul_one]
  refine add_le_add le_rfl ?_
  simp_rw [jumps_step]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ => ?_
  have h3 := rise_sum (n := m) (show 0 ≤ s i - h by linarith [hs i]) (show s i - h < s i by linarith) (h1 i) hn
  rw [← one_mul (V i * (1 - C.S (s i - 2 * h))).trace, ← h3, Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h4 := rise_mono (show s i - h < s i by linarith) (frac_mono m (Nat.le_succ j))
  rcases le_total (((j + 1 : ℕ) : ℝ) / m) (s i - h) with h5 | h5
  · rw [rise_low (by linarith) h5, rise_low (by linarith) ((frac_mono m (Nat.le_succ j)).trans h5)]
    simp
  · refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h4)
    have h6 : s i - 2 * h ≤ (j:ℝ) / m := by
      push_cast at h5; rw [add_div] at h5; linarith
    have h7 := trace_mul_nonneg (hV i) (C.mono _ _ (by linarith [h2 i]) h6 (frac_mem hn hj'.le).2)
    rw [Matrix.mul_sub, Matrix.trace_sub] at h7
    rw [Matrix.mul_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub]
    linarith
end Steps

/-- **One displacement for all prices.** -/
theorem balanced {t v : ℝ} (hv : 0 ≤ v) (h : ∀ P : Price r, ∃ D, Meets Y Δ t D ∧ Y.cost P D < v * budget C P) {N : ℕ} {s : Fin N → ℝ}
    (hs : ∀ i, 0 < s i ∧ s i ≤ 1) {η : ℝ} (hη : 0 < η) :
    ∃ D, Meets Y Δ t D ∧ Below (second μ D) (v • 1 + η • 1) ∧ ∀ i, Below (Y.res D (s i)) (v • (1 - C.S (s i)) + η • 1) := by
  by_contra hno
  let tup (D : Ω → Ev r) : Option (Fin N) → Mt r := fun o => o.elim (second μ D) fun i => Y.res D (s i)
  let b : Option (Fin N) → Mt r := fun o => o.elim (v • 1) fun i => v • (1 - C.S (s i))
  obtain ⟨V, hV, hV0, hVT⟩ := separate (T := {X | ∃ D, Meets Y Δ t D ∧ X = tup D}) (b := b) (η := η)
    ⟨_, _, meets_move Y Δ t, rfl⟩
    (by
      rintro _ ⟨D, -, rfl⟩ (_ | i)
      · exact second_symm D
      · exact second_symm _)
    (by
      rintro _ ⟨D, hD, rfl⟩ _ ⟨E, hE, rfl⟩ q h0 h1
      refine ⟨_, ⟨_, meets_blend Y Δ hD hE h0 h1, rfl⟩, ?_⟩
      rintro (_ | i)
      · exact second_blend hD.2.1 hE.2.1 h0 h1
      · exact res_blend Y hD.2.1 hE.2.1 h0 h1 (s i))
    (by
      rintro (_ | i)
      · simp [b, Matrix.IsHermitian]
      · have h2 := C.mono (s i) 1 (hs i).1.le (hs i).2 le_rfl
        rw [C.last] at h2
        exact (h2.smul hv).1)
    hη
    (by
      rintro ⟨_, ⟨D, hD, rfl⟩, h1⟩
      exact hno ⟨D, hD, h1 none, fun i => h1 (some i)⟩)
  rw [Fintype.sum_option] at hV0
  set T := (V none).trace + ∑ i : Fin N, (V (some i)).trace with hT
  -- the length of the jumps
  have hlim : Tendsto (fun x : ℝ => v * ∑ i : Fin N, (V (some i) * (C.S (s i) - C.S (s i - 2 * x))).trace) (𝓝[>] 0) (𝓝 0) := by
    have h1 (i : Fin N) : Tendsto (fun x : ℝ => (V (some i) * (C.S (s i) - C.S (s i - 2 * x))).trace) (𝓝[>] 0) (𝓝 0) := by
      have h2 : Tendsto (fun x : ℝ => s i - 2 * x) (𝓝[>] 0) (𝓝[Icc 0 1] (s i)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have : Tendsto (fun x : ℝ => s i - 2 * x) (𝓝 0) (𝓝 (s i - 2 * 0)) := (Continuous.tendsto (by fun_prop) 0)
          rw [mul_zero, sub_zero] at this
          exact this.mono_left nhdsWithin_le_nhds
        · have h3 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < s i / 2 := nhdsWithin_le_nhds (gt_mem_nhds (half_pos (hs i).1))
          filter_upwards [h3, self_mem_nhdsWithin] with x h4 h5
          have h5' : 0 < x := h5
          exact ⟨by linarith, by linarith [(hs i).2]⟩
      have h3 := (C.cont (s i) ⟨(hs i).1.le, (hs i).2⟩).tendsto.comp h2
      have h4 : Continuous fun R : Mt r => (V (some i) * (C.S (s i) - R)).trace :=
        (continuous_const.matrix_mul (continuous_const.sub continuous_id)).matrix_trace
      have h5 := (h4.tendsto (C.S (s i))).comp h3
      rw [sub_self, Matrix.mul_zero, Matrix.trace_zero] at h5
      exact h5
    have h2 := (tendsto_finsetSum Finset.univ fun i _ => h1 i).const_mul v
    simpa using h2
  obtain ⟨x, hx1, hx2, hx3⟩ : ∃ x : ℝ, 0 < x ∧ (∀ i, 2 * x ≤ s i) ∧ v * ∑ i : Fin N, (V (some i) * (C.S (s i) - C.S (s i - 2 * x))).trace < η * T / 4 := by
    have h1 : ∀ᶠ x : ℝ in 𝓝[>] 0, ∀ i, 2 * x ≤ s i := eventually_all.mpr fun i => by
      have h3 : ∀ᶠ x : ℝ in 𝓝[>] 0, x < s i / 2 := nhdsWithin_le_nhds (gt_mem_nhds (half_pos (hs i).1))
      exact h3.mono fun x h => by linarith
    obtain ⟨x, ⟨a, b⟩, c⟩ := ((h1.and (hlim.eventually (gt_mem_nhds (show 0 < η * T / 4 by positivity)))).and self_mem_nhdsWithin).exists
    exact ⟨x, c, a, b⟩
  let ε : ℝ := η * T / (4 * (v * r + 1))
  have hε : 0 < ε := by positivity
  have hε1 : v * (ε * r) ≤ η * T / 4 := by
    have h1 : ε * (4 * (v * r + 1)) = η * T := div_mul_cancel₀ _ (by positivity)
    nlinarith [mul_nonneg hv (Nat.cast_nonneg (α := ℝ) r)]
  have hA : (V none + ε • (1 : Mt r)).PosDef := (Matrix.PosDef.one.smul hε).posSemidef_add (hV none)
  let P := jumps hx1 (s := s) (fun i => by linarith [hx2 i]) hA (V := fun i => V (some i)) (fun i => hV (some i))
  obtain ⟨D, hD, hc⟩ := h P
  have h1 := jumps_cost Y hx1 (s := s) (fun i => by linarith [hx2 i]) hA (V := fun i => V (some i)) (fun i => hV (some i)) (fun i => (hs i).2) hD.2.1
  have h2 := jumps_budget (C := C) hx1 (s := s) (fun i => by linarith [hx2 i]) hA (V := fun i => V (some i)) (fun i => hV (some i)) (fun i => (hs i).2) hx2
  have h3 := hVT _ ⟨D, hD, rfl⟩
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_option, ← hT] at h3
  simp only [tup, b, Option.elim] at h3
  have h4 : (V none * second μ D).trace ≤ ((V none + ε • (1 : Mt r)) * second μ D).trace := by
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    exact le_add_of_nonneg_right (mul_nonneg hε.le (quad_nonneg hD.2.1 PosSemidef.one))
  have h5 := mul_le_mul_of_nonneg_left h2 hv
  have h6 : (V none + ε • (1 : Mt r)).trace = (V none).trace + ε * r := by simp
  have h7 : ∑ i : Fin N, (V (some i) * (1 - C.S (s i - 2 * x))).trace = ∑ i : Fin N, (V (some i) * (1 - C.S (s i))).trace +
      ∑ i : Fin N, (V (some i) * (C.S (s i) - C.S (s i - 2 * x))).trace := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Matrix.trace_add, ← Matrix.mul_add]; congr 2; abel
  have h8 : ∑ i : Fin N, (V (some i) * (v • (1 - C.S (s i)))).trace = v * ∑ i : Fin N, (V (some i) * (1 - C.S (s i))).trace := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have h9 : (V none * (v • (1 : Mt r))).trace = v * (V none).trace := by rw [Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  rw [h6, h7] at h5
  rw [h8, h9] at h3
  linarith

theorem testCost_bdd (hr : 0 < r) (Z : Paths r) (C : Plan r) (t : ℝ) : BddAbove (range fun P : Price r => testCost Δ (Z.flow C) P t) := by
  refine ⟨(resGame Δ hr Z).worst C t ^ 2, ?_⟩
  rintro _ ⟨P, rfl⟩
  have h1 : testCost Δ (Z.flow C) P t = ((resGame Δ hr Z).test C P).price t ^ 2 :=
    (testCost_eq Δ hr (Z.flow C) P t).symm.trans ((resGame Δ hr Z).cost_test C P t)
  simp only [h1]
  exact pow_le_pow_left₀ (((resGame Δ hr Z).test C P).lower (((resGame Δ hr Z).test C P).nonneg _)) ((resGame Δ hr Z).below C P t) _

/-- A margin below the restricted threshold gives one schedule with such displacements. -/
theorem res_balanced (hr : 0 < r) (Z : Paths r) {t v : ℝ} (h : deltaRes Δ hr Z t < v) : ∃ C : Plan r, ∀ {N : ℕ} {s : Fin N → ℝ},
    (∀ i, 0 < s i ∧ s i ≤ 1) → ∀ η : ℝ, 0 < η →
    ∃ D, Meets (Z.flow C) Δ t D ∧ Below (second (Z.μ C) D) (v • 1 + η • 1) ∧
      ∀ i, Below ((Z.flow C).res D (s i)) (v • (1 - C.1.S (s i)) + η • 1) := by
  rw [deltaRes_eq] at h
  obtain ⟨C, hC⟩ := exists_lt_of_ciInf_lt h
  have hv : 0 ≤ v := by
    refine le_trans ?_ h.le
    rw [← deltaRes_eq]; exact ((deltaRes_curve Δ hr Z).2.2.1 t).le
  refine ⟨C, fun {N s} hs η hη => balanced (Z.flow C) Δ hv (fun P => ?_) hs hη⟩
  have h1 := (le_ciSup (testCost_bdd Δ hr Z C t) P).trans_lt hC
  have hV := budget_pos (C := C.1) P hr
  rw [testCost, div_lt_iff₀ hV] at h1
  have : Nonempty {D // Meets (Z.flow C) Δ t D} := ⟨⟨_, meets_move _ Δ t⟩⟩
  obtain ⟨⟨D, hD⟩, h2⟩ := exists_lt_of_ciInf_lt h1
  exact ⟨D, hD, h2⟩
end Multi
#print axioms Multi.res_balanced
