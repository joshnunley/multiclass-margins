import Pursuit.Quad
/-! The cost over a schedule and its approximations on grids. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

theorem part_nonneg (x : ℝ) : 0 ≤ part x := le_max_left _ _
theorem part_le (x : ℝ) : part x ≤ 1 := max_le zero_le_one (min_le_right _ _)
theorem part_mono : Monotone part := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
theorem part_of_le {x : ℝ} (h : x ≤ 0) : part x = 0 := by
  rw [part, min_eq_left (h.trans zero_le_one), max_eq_left h]
theorem part_of_ge {x : ℝ} (h : 1 ≤ x) : part x = 1 := by
  rw [part, min_eq_right h, max_eq_right zero_le_one]
theorem part_of_mem {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : part x = x := by
  rw [part, min_eq_left h1, max_eq_right h0]
theorem part_continuous : Continuous part := by unfold part; fun_prop

namespace Sched
variable (S : Sched r)

theorem inv_pos (t : ℝ) : (S.inv t).PosDef := by
  refine S.pos.add_posSemidef (posSemidef_sum _ fun j _ => (S.psd j).smul ?_)
  exact mul_nonneg (S.nonneg j) (sub_nonneg.mpr (part_le _))

theorem inv_unit (t : ℝ) : IsUnit (S.inv t).det := (Matrix.isUnit_iff_isUnit_det _).mp (S.inv_pos t).isUnit

theorem inv_continuous : Continuous S.inv := by
  unfold inv
  refine continuous_const.add (continuous_finsetSum _ fun j _ => ?_)
  exact (continuous_const.mul (continuous_const.sub (part_continuous.comp (continuous_id.sub continuous_const)))).smul
    continuous_const

theorem price_continuous : Continuous S.price := by
  have h : S.price = fun t => (S.inv t).det⁻¹ • (S.inv t).adjugate := by
    funext t; rw [price, Matrix.inv_def, Ring.inverse_eq_inv']
  rw [h]
  exact (S.inv_continuous.matrix_det.inv₀ fun t => (S.inv_unit t).ne_zero).smul S.inv_continuous.matrix_adjugate

theorem price_pos (t : ℝ) : (S.price t).PosDef := (S.inv_pos t).inv

/-- On one segment the inverse price is linear. -/
theorem inv_segment {j : ℕ} (hj : j < S.m) {s t : ℝ} (hs : j ≤ s) (hs' : s ≤ j + 1) (ht : j ≤ t) (ht' : t ≤ j + 1) :
    S.inv s - S.inv t = (S.lam j * (t - s)) • S.a j := by
  rw [inv, inv, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [← sub_smul, part_of_mem (by linarith) (by linarith), part_of_mem (by linarith) (by linarith)]
    congr 1; ring
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · have h2 : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [part_of_ge (by linarith), part_of_ge (by linarith), sub_self]
    · have h2 : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [part_of_le (by linarith), part_of_le (by linarith), sub_self]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

theorem price_sub (s t : ℝ) : S.price t - S.price s = S.price t * (S.inv s - S.inv t) * S.price s := by
  rw [Matrix.mul_sub, Matrix.sub_mul, price, price, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (S.inv_unit s),
    Matrix.nonsing_inv_mul _ (S.inv_unit t), Matrix.mul_one, Matrix.one_mul]

/-- The density of the price. -/
def rate (j : ℕ) (t : ℝ) : Matrix (Fin r) (Fin r) ℝ := S.price t * S.a j * S.price t

theorem rate_continuous (j : ℕ) : Continuous (S.rate j) :=
  (S.price_continuous.matrix_mul continuous_const).matrix_mul S.price_continuous

theorem rate_psd (j : ℕ) (t : ℝ) : (S.rate j t).PosSemidef := by
  have := (S.psd j).mul_mul_conjTranspose_same (S.price t)
  rwa [(S.price_pos t).1.eq] at this

/-- The growth of the price over a part of a segment. -/
theorem price_int {j : ℕ} (hj : j < S.m) {s t : ℝ} (hs : j ≤ s) (hst : s ≤ t) (ht : t ≤ j + 1) (M : Matrix (Fin r) (Fin r) ℝ) :
    ∫ x in s..t, S.lam j * (S.rate j x * M).trace = ((S.price t - S.price s) * M).trace := by
  have hc : Continuous fun x => S.lam j * (S.rate j x * M).trace :=
    continuous_const.mul ((S.rate_continuous j).matrix_mul continuous_const).matrix_trace
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hst (f := fun x => (S.price x * M).trace)
    (f' := fun x => S.lam j * (S.rate j x * M).trace)
    (S.price_continuous.matrix_mul continuous_const).matrix_trace.continuousOn (fun x hx => ?_)
    (hc.intervalIntegrable _ _)
  · rw [h, ← Matrix.trace_sub, ← Matrix.sub_mul]
  rw [hasDerivAt_iff_tendsto_slope]
  have h1 : Tendsto (fun y => S.lam j * (S.price y * S.a j * S.price x * M).trace) (𝓝[≠] x)
      (𝓝 (S.lam j * (S.rate j x * M).trace)) := by
    have hc2 : Continuous fun y => S.lam j * (S.price y * S.a j * S.price x * M).trace :=
      continuous_const.mul ((((S.price_continuous.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
        continuous_const).matrix_trace)
    exact (hc2.tendsto x).mono_left nhdsWithin_le_nhds
  refine h1.congr' ?_
  have h2 : Ioo s t ∈ 𝓝[≠] x := mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hx.1 hx.2)
  filter_upwards [h2, self_mem_nhdsWithin] with y hy hyx
  have h3 : y - x ≠ 0 := sub_ne_zero.mpr hyx
  rw [slope_def_field, ← Matrix.trace_sub, ← Matrix.sub_mul, S.price_sub x y,
    S.inv_segment hj (by linarith [hx.1]) (by linarith [hx.2]) (by linarith [hy.1]) (by linarith [hy.2]), eq_div_iff h3]
  simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  ring

/-- Uniform control of the growth of the price between nearby dates. -/
theorem price_small {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ k < S.m * n,
    ‖act (S.price ((k + 1 : ℕ) / n) - S.price (k / n))‖ ≤ ε := by
  have hc : Continuous fun t => act (S.price t) := by
    have h1 : Continuous fun M : Matrix (Fin r) (Fin r) ℝ => act M :=
      LinearMap.continuous_of_finiteDimensional ((toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)
    exact h1.comp S.price_continuous
  have hu := (isCompact_Icc (a := (0:ℝ)) (b := S.m)).uniformContinuousOn_of_continuous hc.continuousOn
  rw [Metric.uniformContinuousOn_iff_le] at hu
  obtain ⟨δ, hδ, h⟩ := hu ε hε
  obtain ⟨n₀, hn⟩ := exists_nat_gt (1 / δ)
  have hn0 : (0:ℝ) < n₀ := (one_div_pos.mpr hδ).trans hn
  refine ⟨n₀, by exact_mod_cast hn0, fun n hnn k hk => ?_⟩
  have hnr : (n₀:ℝ) ≤ n := by exact_mod_cast hnn
  have hnp : (0:ℝ) < n := hn0.trans_le hnr
  have h1 : ((k + 1 : ℕ) : ℝ) ≤ S.m * n := by exact_mod_cast hk
  have h2 : ((k + 1 : ℕ) : ℝ) / n ≤ S.m := by rwa [div_le_iff₀ hnp]
  have h3 : (k:ℝ) / n ≤ ((k + 1 : ℕ) : ℝ) / n := div_le_div_of_nonneg_right (by push_cast; linarith) hnp.le
  have := h _ ⟨by positivity, h2⟩ _ ⟨by positivity, h3.trans h2⟩ (by
    rw [Real.dist_eq, ← sub_div]
    push_cast
    rw [add_sub_cancel_left, abs_of_pos (by positivity)]
    calc 1 / (n:ℝ) ≤ 1 / n₀ := one_div_le_one_div_of_le hn0 hnr
      _ ≤ δ := by rw [div_le_iff₀ hn0]; rw [div_lt_iff₀ hδ] at hn; linarith)
  rwa [dist_eq_norm, act, act, ← map_sub] at this
end Sched

theorem sum_range_mul (m n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (m * n), f k = ∑ j ∈ Finset.range m, ∑ i ∈ Finset.range n, f (j * n + i) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : System S ρ μ) {D : Ω → Ev r}

/-- The filtration at the dates of a grid. -/
@[reducible] def System.at (n : ℕ) (k : ℕ) : MeasurableSpace Ω := Y.F ((k:ℝ) / n)

theorem System.at_mono (n : ℕ) : Monotone (Y.at n) := fun i j h =>
  Y.F.mono (div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n))

theorem System.at_le (n k : ℕ) : Y.at n k ≤ mΩ := Y.F.le _

theorem System.res_anti (hD : MemLp D 2 μ) {M : Mt r} (hM : M.PosSemidef) :
    Antitone fun t => (M * Y.res D t).trace := fun _ t h => res_mono (Y.F.mono h) (Y.F.le t) hD hM

theorem trace_vec (u : Fin r → ℝ) (M : Mt r) : (vecMulVec u u * M).trace = ∑ i, ∑ j, u i * u j * M j i := by
  rw [Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun j _ => by rw [vecMulVec_apply]

theorem System.res_meas (hD : MemLp D 2 μ) (i j : Fin r) : Measurable fun t => Y.res D t i j := by
  classical
  have hq (u : Fin r → ℝ) : Measurable fun t => (vecMulVec u u * Y.res D t).trace :=
    (Y.res_anti hD (by simpa using posSemidef_vecMulVec_self_star u)).measurable
  have hs (t) (a b : Fin r) : Y.res D t a b = Y.res D t b a := by
    simp only [res, second, Matrix.of_apply]
    exact integral_congr_ae (Eventually.of_forall fun ω => mul_comm _ _)
  have e (t) : Y.res D t i j = ((vecMulVec (Pi.single i 1 + Pi.single j 1) (Pi.single i 1 + Pi.single j 1) * Y.res D t).trace -
      (vecMulVec (Pi.single i 1) (Pi.single i 1) * Y.res D t).trace -
      (vecMulVec (Pi.single j 1) (Pi.single j 1) * Y.res D t).trace) / 2 := by
    simp only [trace_vec, Pi.add_apply, add_mul, mul_add, Finset.sum_add_distrib, Pi.single_apply, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [hs t j i]; ring
  simp_rw [e]
  exact (((hq _).sub (hq _)).sub (hq _)).div_const 2

theorem System.rate_int (hD : MemLp D 2 μ) (j : ℕ) (s t : ℝ) :
    IntervalIntegrable (fun x => S.lam j * (S.rate j x * Y.res D x).trace) volume s t := by
  have hc : Continuous fun x => S.lam j * (S.rate j x * second μ D).trace :=
    continuous_const.mul ((S.rate_continuous j).matrix_mul continuous_const).matrix_trace
  refine (hc.intervalIntegrable s t).mono_fun ?_ (Eventually.of_forall fun x => ?_)
  · refine Measurable.aestronglyMeasurable (measurable_const.mul ?_)
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.measurable_fun_sum _ fun a _ => Finset.measurable_fun_sum _ fun b _ => ?_
    exact ((S.rate_continuous j).matrix_elem a b).measurable.mul (Y.res_meas hD b a)
  · have h1 := quad_nonneg (res_memLp (Y.F.le x) hD) (S.rate_psd j x)
    have h2 := res_le (Y.F.le x) hD (S.rate_psd j x)
    show ‖S.lam j * (S.rate j x * second μ (D - μ[D | Y.F x])).trace‖ ≤ ‖S.lam j * (S.rate j x * second μ D).trace‖
    rw [Real.norm_of_nonneg (mul_nonneg (S.nonneg j) h1), Real.norm_of_nonneg (mul_nonneg (S.nonneg j) (h1.trans h2))]
    exact mul_le_mul_of_nonneg_left h2 (S.nonneg j)

/-- The cost gained over a part of a segment lies between two steps. -/
theorem System.rate_between (hD : MemLp D 2 μ) {j : ℕ} (hj : j < S.m) {s t : ℝ} (hs : j ≤ s) (hst : s ≤ t) (ht : t ≤ j + 1) :
    ((S.price t - S.price s) * Y.res D t).trace ≤ ∫ x in s..t, S.lam j * (S.rate j x * Y.res D x).trace ∧
    ∫ x in s..t, S.lam j * (S.rate j x * Y.res D x).trace ≤ ((S.price t - S.price s) * Y.res D s).trace := by
  have hc (M : Mt r) : IntervalIntegrable (fun x => S.lam j * (S.rate j x * M).trace) volume s t :=
    (continuous_const.mul ((S.rate_continuous j).matrix_mul continuous_const).matrix_trace).intervalIntegrable _ _
  rw [← S.price_int hj hs hst ht, ← S.price_int hj hs hst ht]
  constructor
  · refine intervalIntegral.integral_mono_on hst (hc _) (Y.rate_int hD j s t) fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (Y.res_anti hD (S.rate_psd j x) hx.2) (S.nonneg j)
  · refine intervalIntegral.integral_mono_on hst (Y.rate_int hD j s t) (hc _) fun x hx => ?_
    exact mul_le_mul_of_nonneg_left (Y.res_anti hD (S.rate_psd j x) hx.1) (S.nonneg j)

/-- The cost on the grid with `n` steps in each segment. -/
def System.grid (D : Ω → Ev r) (n : ℕ) : ℝ := frame μ (fun k => S.price ((k:ℝ) / n)) (Y.at n) (S.m * n) D

theorem System.cost_split (hD : MemLp D 2 μ) {n : ℕ} (hn : 0 < n) : Y.cost D = (S.price 0 * second μ D).trace +
    ∑ j ∈ Finset.range S.m, ∑ i ∈ Finset.range n,
      ∫ x in (((j * n + i : ℕ) : ℝ) / n)..(((j * n + i + 1 : ℕ) : ℝ) / n), S.lam j * (S.rate j x * Y.res D x).trace := by
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [cost]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (n := n)
    (a := fun i => ((j * n + i : ℕ) : ℝ) / n) (f := fun x => S.lam j * (S.rate j x * Y.res D x).trace)
    fun i _ => Y.rate_int hD j _ _
  simp only [← add_assoc] at h
  rw [h]
  have e1 : ((j * n + 0 : ℕ) : ℝ) / n = j := by push_cast; field_simp; ring
  have e2 : ((j * n + n : ℕ) : ℝ) / n = j + 1 := by push_cast; field_simp
  rw [e1, e2]; rfl

theorem System.grid_split (D : Ω → Ev r) (n : ℕ) : Y.grid D n = (S.price 0 * second μ D).trace +
    ∑ j ∈ Finset.range S.m, ∑ i ∈ Finset.range n,
      ((S.price (((j * n + i + 1 : ℕ) : ℝ) / n) - S.price (((j * n + i : ℕ) : ℝ) / n)) *
        Y.res D (((j * n + i : ℕ) : ℝ) / n)).trace := by
  rw [grid, frame, sum_range_mul]
  simp only [Nat.cast_zero, zero_div]
  rfl

theorem grid_dates {n : ℕ} (hn : 0 < n) {j i : ℕ} (hi : i < n) : (j:ℝ) ≤ ((j * n + i : ℕ) : ℝ) / n ∧
    ((j * n + i : ℕ) : ℝ) / n ≤ ((j * n + i + 1 : ℕ) : ℝ) / n ∧ ((j * n + i + 1 : ℕ) : ℝ) / n ≤ j + 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast hi
  refine ⟨?_, ?_, ?_⟩
  · rw [le_div_iff₀ hn']; push_cast; linarith [Nat.cast_nonneg (α := ℝ) i]
  · exact div_le_div_of_nonneg_right (by push_cast; linarith) hn'.le
  · rw [div_le_iff₀ hn']; push_cast; nlinarith

/-- The cost is at most its value on a grid. -/
theorem System.cost_le_grid (hD : MemLp D 2 μ) {n : ℕ} (hn : 0 < n) : Y.cost D ≤ Y.grid D n := by
  rw [Y.cost_split hD hn, Y.grid_split]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun i hi => ?_)
  obtain ⟨h1, h2, h3⟩ := grid_dates hn (j := j) (Finset.mem_range.mp hi)
  exact (Y.rate_between hD (Finset.mem_range.mp hj) h1 h2 h3).2

/-- The value on a fine grid is close to the cost, uniformly over vectors of bounded size. -/
theorem System.grid_near {c : ℝ} (hc0 : 0 ≤ c) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ D : Ω → Ev r, MemLp D 2 μ →
    ((1 : Mt r) * second μ D).trace ≤ c → Y.grid D n ≤ Y.cost D + ε := by
  obtain ⟨n₀, h0, h⟩ := S.price_small (div_pos hε (by linarith : 0 < c + 1))
  refine ⟨n₀, h0, fun n hn D hD hDc => ?_⟩
  have hnp : 0 < n := h0.trans_le hn
  set δ := ε / (c + 1) with hδ
  let g (k : ℕ) : ℝ := ((1 : Mt r) * Y.res D ((k:ℝ) / n)).trace
  have h1 : ∑ j ∈ Finset.range S.m, ∑ i ∈ Finset.range n, δ * (g (j * n + i) - g (j * n + i + 1)) ≤ ε := by
    rw [← sum_range_mul S.m n fun k => δ * (g k - g (k + 1)), ← Finset.mul_sum, Finset.sum_range_sub']
    have a1 : g 0 ≤ c := (res_le (Y.F.le _) hD PosSemidef.one).trans hDc
    have a2 : 0 ≤ g (S.m * n) := quad_nonneg (res_memLp (Y.F.le _) hD) PosSemidef.one
    have hd : 0 < δ := div_pos hε (by linarith)
    calc δ * (g 0 - g (S.m * n)) ≤ δ * (c + 1) := mul_le_mul_of_nonneg_left (by linarith) hd.le
      _ = ε := by rw [hδ]; field_simp
  rw [Y.cost_split hD hnp, Y.grid_split]
  refine (?_ : _ ≤ _).trans (add_le_add le_rfl h1)
  rw [add_assoc, ← Finset.sum_add_distrib]
  refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨d1, d2, d3⟩ := grid_dates hnp (j := j) (Finset.mem_range.mp hi)
  have b1 := (Y.rate_between hD (Finset.mem_range.mp hj) d1 d2 d3).1
  set s := ((j * n + i : ℕ) : ℝ) / n
  set t := ((j * n + i + 1 : ℕ) : ℝ) / n
  have hF := Y.F.mono d2
  have hM : (S.price t - S.price s).IsHermitian := (S.price_pos t).1.sub (S.price_pos s).1
  have b2 := res_split hF (Y.F.le t) hD hM
  have b3 := res_split hF (Y.F.le t) hD (M := 1) isHermitian_one
  have hk : j * n + i < S.m * n := by
    have := Finset.mem_range.mp hj; have := Finset.mem_range.mp hi
    calc j * n + i < j * n + n := by omega
      _ = (j + 1) * n := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
  have b4 := quad_le ((cond_memLp (Y.F.le t) hD).sub (cond_memLp (Y.F.le s) hD)) (h n hn _ hk)
  have b5 : g (j * n + i) - g (j * n + i + 1) = ((1 : Mt r) * second μ (μ[D | Y.F t] - μ[D | Y.F s])).trace := by
    show ((1 : Mt r) * second μ (D - μ[D | Y.F s])).trace - ((1 : Mt r) * second μ (D - μ[D | Y.F t])).trace = _
    rw [b3]; ring
  rw [b5]
  show ((S.price t - S.price s) * second μ (D - μ[D | Y.F s])).trace ≤ _
  rw [b2]
  exact add_le_add b1 b4

/-- The value on a fine grid is close to the cost. -/
theorem System.grid_le_cost (hD : MemLp D 2 μ) {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
    Y.grid D n ≤ Y.cost D + ε := by
  obtain ⟨n₀, h0, h⟩ := Y.grid_near (quad_nonneg hD PosSemidef.one) hε
  exact ⟨n₀, h0, fun n hn => h n hn D hD le_rfl⟩

/-- The cost is at least its first term. -/
theorem System.first_le_cost (hD : MemLp D 2 μ) : (S.price 0 * second μ D).trace ≤ Y.cost D := by
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (S.nonneg j) ?_)
  refine intervalIntegral.integral_nonneg (by linarith) fun t _ => ?_
  exact quad_nonneg (res_memLp (Y.F.le t) hD) (S.rate_psd j t)

theorem System.cost_nonneg (hD : MemLp D 2 μ) : 0 ≤ Y.cost D :=
  (quad_nonneg hD (S.price_pos 0).posSemidef).trans (Y.first_le_cost hD)
end Projection.Law
#print axioms Projection.Law.System.cost_le_grid
#print axioms Projection.Law.System.grid_le_cost
