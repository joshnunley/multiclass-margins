import Pursuit.Polygon
/-! The cost of a displacement is the square of a norm, and the budget of a schedule and
price is the cost of the final Gaussian vector. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

section Second
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {D E : Ω → Ev r}

/-- The mixed term of two vectors. -/
def pair (μ : Measure Ω) (M : Mt r) (D E : Ω → Ev r) : ℝ := ∫ ω, ⟪act M (D ω), E ω⟫ ∂μ

theorem quad_line (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) {M : Mt r} (hM : M.IsHermitian) (x : ℝ) :
    (M * second μ (D + x • E)).trace = (M * second μ D).trace + 2 * x * pair μ M D E + x ^ 2 * (M * second μ E).trace := by
  rw [trace_second (hD.add (hE.const_smul x)), trace_second hD, trace_second hE, pair]
  have i1 := ip_int hD (MemLp.act' hD M)
  have i2 := ip_int hE (MemLp.act' hE M)
  have i3 := ip_int (MemLp.act' hD M) hE
  have e (ω) : ⟪(D + x • E) ω, act M ((D + x • E) ω)⟫ =
      (⟪D ω, act M (D ω)⟫ + 2 * x * ⟪act M (D ω), E ω⟫) + x ^ 2 * ⟪E ω, act M (E ω)⟫ := by
    rw [Pi.add_apply, Pi.smul_apply, map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, real_inner_smul_left,
      real_inner_smul_left, real_inner_smul_right, real_inner_smul_right, act_symm hM (D ω) (E ω), real_inner_comm (act M (D ω)) (E ω),
      act_symm hM (D ω) (E ω)]; ring
  have a1 : ∫ ω, ⟪(D + x • E) ω, act M ((D + x • E) ω)⟫ ∂μ =
      ∫ ω, (⟪D ω, act M (D ω)⟫ + 2 * x * ⟪act M (D ω), E ω⟫) ∂μ + ∫ ω, x ^ 2 * ⟪E ω, act M (E ω)⟫ ∂μ := by
    simp_rw [e]; exact integral_add (i1.add (i3.const_mul _)) (i2.const_mul _)
  rw [a1, integral_add i1 (i3.const_mul _), integral_const_mul, integral_const_mul]

theorem res_line {G : MeasurableSpace Ω} (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) (x : ℝ) :
    (D + x • E) - μ[D + x • E | G] =ᵐ[μ] (D - μ[D | G]) + x • (E - μ[E | G]) := by
  filter_upwards [condExp_add (hD.integrable one_le_two) ((hE.integrable one_le_two).smul x) G, condExp_smul x E G] with ω h1 h2
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply] at h1 h2 ⊢
  rw [h1, h2, smul_sub]; abel
end Second

variable {C : Clock r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C ρ μ) (P : Price r) {D E : Ω → Ev r}

/-- Along a line of displacements a grid cost is a quadratic polynomial. -/
theorem grid_line (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) {n : ℕ} (hn : 0 < n) :
    ∃ b, ∀ x : ℝ, Y.grid P (D + x • E) n = Y.grid P D n + x * b + x ^ 2 * Y.grid P E n := by
  let R (F : Ω → Ev r) (j : ℕ) := F - μ[F | Y.F ((j:ℝ) / n)]
  let M (j : ℕ) := P.K (((j + 1 : ℕ) : ℝ) / n) - P.K ((j:ℝ) / n)
  have hM {j : ℕ} (hj : j ∈ Finset.range n) : (M j).IsHermitian :=
    (P.mono _ _ (frac_mem hn (Finset.mem_range.mp hj).le).1 (frac_mono n (Nat.le_succ j)) (frac_mem hn (Finset.mem_range.mp hj)).2).1
  refine ⟨2 * pair μ (P.K 0) D E + ∑ j ∈ Finset.range n, 2 * pair μ (M j) (R D j) (R E j), fun x => ?_⟩
  rw [Y.grid_split, Y.grid_split P D, Y.grid_split P E, quad_line hD hE P.pos.1]
  have h (j) (hj : j ∈ Finset.range n) : (M j * Y.res (D + x • E) ((j:ℝ) / n)).trace =
      (M j * Y.res D ((j:ℝ) / n)).trace + x * (2 * pair μ (M j) (R D j) (R E j)) + x ^ 2 * (M j * Y.res E ((j:ℝ) / n)).trace := by
    rw [Flow.res, second_congr (res_line hD hE x), quad_line (res_memLp (Y.F.le _) hD) (res_memLp (Y.F.le _) hE) (hM hj)]
    simp only [Flow.res, R]; ring
  rw [Finset.sum_congr rfl h, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum (a := x), ← Finset.mul_sum (a := x ^ 2)]
  simp only [M]; ring

/-- The cost along a line of displacements. -/
theorem cost_line (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) :
    ∃ b, ∀ x : ℝ, Y.cost P (D + x • E) = Y.cost P D + x * b + x ^ 2 * Y.cost P E := by
  refine ⟨Y.cost P (D + E) - Y.cost P D - Y.cost P E, fun x => ?_⟩
  have h (F : Ω → Ev r) (hF : MemLp F 2 μ) := (Y.grid_tendsto P hF)
  refine tendsto_nhds_unique (h _ (hD.add (hE.const_smul x))) ?_
  have h1 := (((h D hD).add (((h _ (hD.add hE)).sub (h D hD)).sub (h E hE) |>.const_mul x)).add ((h E hE).const_mul (x ^ 2)))
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  obtain ⟨b, hb⟩ := grid_line Y P hD hE hn
  have h2 := hb 1
  rw [one_smul] at h2
  rw [hb x, h2]; ring

theorem cost_smul (hD : MemLp D 2 μ) (x : ℝ) : Y.cost P (x • D) = x ^ 2 * Y.cost P D := by
  refine tendsto_nhds_unique (Y.grid_tendsto P (hD.const_smul x)) ?_
  have e : Y.grid P (x • D) = fun n => x ^ 2 * Y.grid P D n := funext fun n => Y.grid_smul P x D n
  rw [e]
  exact (Y.grid_tendsto P hD).const_mul _

theorem cost_congr (h : D =ᵐ[μ] E) : Y.cost P D = Y.cost P E := by
  refine iInf_congr fun n => ?_
  rw [Y.grid_split, Y.grid_split, second_congr h]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Flow.res, Flow.res]
  congr 2
  exact second_congr (h.sub (condExp_congr_ae h))

/-- The square root of the cost. -/
def size (D : Ω → Ev r) : ℝ := Real.sqrt (Y.cost P D)

theorem size_nonneg (D : Ω → Ev r) : 0 ≤ size Y P D := Real.sqrt_nonneg _

theorem size_sq (hD : MemLp D 2 μ) : size Y P D ^ 2 = Y.cost P D := Real.sq_sqrt (Y.cost_nonneg P hD)

theorem size_smul (hD : MemLp D 2 μ) (x : ℝ) : size Y P (x • D) = |x| * size Y P D := by
  rw [size, cost_smul Y P hD, Real.sqrt_mul (sq_nonneg x), Real.sqrt_sq_eq_abs]; rfl

/-- **The square root of the cost satisfies the triangle inequality.** -/
theorem size_add (hD : MemLp D 2 μ) (hE : MemLp E 2 μ) : size Y P (D + E) ≤ size Y P D + size Y P E := by
  obtain ⟨b, hb⟩ := cost_line Y P hD hE
  have hp (x : ℝ) : 0 ≤ Y.cost P E * (x * x) + b * x + Y.cost P D := by
    have := Y.cost_nonneg P (hD.add (hE.const_smul x)); rw [hb x] at this; linarith
  have h1 := discrim_le_zero hp
  rw [discrim] at h1
  have h2 : b ≤ 2 * (size Y P D * size Y P E) := by
    refine le_of_sq_le_sq ?_ (mul_nonneg zero_le_two (mul_nonneg (size_nonneg Y P D) (size_nonneg Y P E)))
    rw [mul_pow, mul_pow, size_sq Y P hD, size_sq Y P hE]; linarith
  have h3 := hb 1
  rw [one_smul] at h3
  refine le_of_sq_le_sq ?_ (add_nonneg (size_nonneg Y P D) (size_nonneg Y P E))
  rw [size_sq Y P (hD.add hE), h3, add_sq, size_sq Y P hD, size_sq Y P hE]; linarith

theorem size_congr (h : D =ᵐ[μ] E) : size Y P D = size Y P E := by rw [size, size, cost_congr Y P h]

/-- The budget `K₀ : I + ∫ (I - S) : dK` with the prices renewed `n` times. -/
def budGrid (C : Clock r) (P : Price r) (n : ℕ) : ℝ := (P.K 0 * 1).trace +
  ∑ j ∈ Finset.range n, ((P.K (((j + 1 : ℕ) : ℝ) / n) - P.K ((j:ℝ) / n)) * (1 - C.S ((j:ℝ) / n))).trace

/-- The budget `V(S, K)`, as the infimum of its upper sums. -/
def budget (C : Clock r) (P : Price r) : ℝ := ⨅ n : ℕ, budGrid C P (n + 1)

/-- A displacement that is dominated like the final Gaussian vector costs at most a multiple of the budget. -/
theorem grid_dom {b : ℝ}
    (h0 : ∀ M : Mt r, M.PosSemidef → (M * second μ D).trace ≤ b * (M * 1).trace) {n : ℕ} (hn : 0 < n)
    (h1 : ∀ M : Mt r, M.PosSemidef → ∀ j < n, (M * Y.res D ((j:ℝ) / n)).trace ≤ b * (M * (1 - C.S ((j:ℝ) / n))).trace) :
    Y.grid P D n ≤ b * budGrid C P n := by
  rw [Y.grid_split, budGrid, mul_add, Finset.mul_sum]
  refine add_le_add (h0 _ P.pos.posSemidef) (Finset.sum_le_sum fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  exact h1 _ (P.mono _ _ (frac_mem hn hj'.le).1 (frac_mono n (Nat.le_succ j)) (frac_mem hn hj').2) _ hj'

theorem budGrid_ge (n : ℕ) : (P.K 0).trace ≤ budGrid C P n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [budGrid]
  · rw [budGrid, Matrix.mul_one]
    refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => ?_)
    have hj' := Finset.mem_range.mp hj
    have h := C.mono _ 1 (frac_mem hn hj'.le).1 (frac_mem hn hj'.le).2 le_rfl
    rw [C.last] at h
    exact trace_mul_nonneg (P.mono _ _ (frac_mem hn hj'.le).1 (frac_mono n (Nat.le_succ j)) (frac_mem hn hj').2) h

theorem budget_ge : (P.K 0).trace ≤ budget C P := le_ciInf fun n => budGrid_ge P (n + 1)

theorem budget_pos (hr : 0 < r) : 0 < budget C P := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  exact P.pos.trace_pos.trans_le (budget_ge P)

theorem budget_le_grid {n : ℕ} (hn : 0 < n) : budget C P ≤ budGrid C P n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ciInf_le ⟨_, by rintro _ ⟨k, rfl⟩; exact budGrid_ge P (k + 1)⟩ k

theorem cost_dom (hD : MemLp D 2 μ) {b : ℝ} (hb : 0 ≤ b)
    (h0 : ∀ M : Mt r, M.PosSemidef → (M * second μ D).trace ≤ b * (M * 1).trace)
    (h1 : ∀ M : Mt r, M.PosSemidef → ∀ s : ℝ, 0 ≤ s → s ≤ 1 → (M * Y.res D s).trace ≤ b * (M * (1 - C.S s)).trace) :
    Y.cost P D ≤ b * budget C P := by
  rw [budget, Real.mul_iInf_of_nonneg hb]
  exact le_ciInf fun n => (Y.cost_le_grid P hD (Nat.succ_pos n)).trans (grid_dom Y P h0 (Nat.succ_pos n) fun M hM j hj =>
    h1 M hM _ (frac_mem (Nat.succ_pos n) hj.le).1 (frac_mem (Nat.succ_pos n) hj.le).2)

/-- A crude bound of the cost by the mean square. -/
theorem cost_le_norm (hD : MemLp D 2 μ) : Y.cost P D ≤ ‖act (P.K 1)‖ * ∫ ω, ‖D ω‖ ^ 2 ∂μ := by
  have h1 := Y.cost_le_grid P hD one_pos
  have h2 : Y.grid P D 1 = (P.K 0 * second μ D).trace + ((P.K 1 - P.K 0) * Y.res D 0).trace := by
    rw [Y.grid_split]; simp
  have h3 : ((P.K 1 - P.K 0) * Y.res D 0).trace ≤ ((P.K 1 - P.K 0) * second μ D).trace :=
    res_le (Y.F.le _) hD (P.mono 0 1 le_rfl zero_le_one le_rfl)
  have h4 := quad_le hD (M := P.K 1) le_rfl
  rw [trace_second hD 1] at h4
  have h5 : ∫ ω, ⟪D ω, act 1 (D ω)⟫ ∂μ = ∫ ω, ‖D ω‖ ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [act, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq]
  rw [h5] at h4
  have h6 : ((P.K 1 - P.K 0) * second μ D).trace = (P.K 1 * second μ D).trace - (P.K 0 * second μ D).trace := by
    rw [Matrix.sub_mul, Matrix.trace_sub]
  linarith
end Multi
#print axioms Multi.size_add
#print axioms Multi.cost_dom
