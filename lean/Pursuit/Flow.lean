import Pursuit.PlanLimit
import Pursuit.Compare
import Pursuit.Pick
/-! Costs for continuous schedules and continuous prices, as limits over grids. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- A continuous schedule: covariances that grow to the identity on the unit interval.
The start `S 0` is what is observed at time zero, and is zero in the main case. -/
structure Clock (r : ℕ) where
  S : ℝ → Mt r
  root : (S 0).PosSemidef
  last : S 1 = 1
  mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → (S t - S s).PosSemidef
  cont : ContinuousOn S (Icc 0 1)

/-- A continuous nondecreasing positive definite price. -/
structure Price (r : ℕ) where
  K : ℝ → Mt r
  pos : (K 0).PosDef
  mono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → (K t - K s).PosSemidef
  cont : ContinuousOn K (Icc 0 1)

theorem frac_mem {n k : ℕ} (hn : 0 < n) (hk : k ≤ n) : 0 ≤ (k:ℝ) / n ∧ (k:ℝ) / n ≤ 1 := by
  refine ⟨by positivity, ?_⟩
  rw [div_le_one (by exact_mod_cast hn)]; exact_mod_cast hk

theorem frac_mono (n : ℕ) {i j : ℕ} (h : i ≤ j) : (i:ℝ) / n ≤ (j:ℝ) / n :=
  div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg n)

theorem frac_last {n : ℕ} (hn : 0 < n) : (n:ℝ) / n = 1 := div_self (by exact_mod_cast hn.ne')

/-- Inversion reverses the order. -/
theorem inv_sub_psd {A B : Mt r} (hA : A.PosDef) (h : (B - A).PosSemidef) : (A⁻¹ - B⁻¹).PosSemidef := by
  have hB : B.PosDef := by have := hA.add_posSemidef h; rwa [add_sub_cancel] at this
  have uA : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hA.isUnit
  have uB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp hB.isUnit
  have h1 : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ uB, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uA, Matrix.mul_one]
  have h2 : A⁻¹ - B⁻¹ = A⁻¹ * (B - A) * B⁻¹ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.nonsing_inv_mul _ uA, Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ uB, Matrix.mul_one]
  have h3 : A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * B⁻¹ + (B⁻¹ * (B - A)) * A⁻¹ * ((B - A) * B⁻¹) := by
    have h4 : A⁻¹ = B⁻¹ + A⁻¹ * (B - A) * B⁻¹ := by rw [← h2]; abel
    calc A⁻¹ - B⁻¹ = B⁻¹ * (B - A) * A⁻¹ := h1
      _ = B⁻¹ * (B - A) * (B⁻¹ + A⁻¹ * (B - A) * B⁻¹) := by rw [← h4]
      _ = _ := by rw [Matrix.mul_add]; simp only [Matrix.mul_assoc]
  have hBi : (B⁻¹)ᴴ = B⁻¹ := hB.inv.1
  have hD : (B - A)ᴴ = B - A := h.1
  rw [h3]
  refine PosSemidef.add ?_ ?_
  · have := h.mul_mul_conjTranspose_same B⁻¹
    rwa [hBi] at this
  · have := hA.inv.posSemidef.mul_mul_conjTranspose_same (B⁻¹ * (B - A))
    rwa [conjTranspose_mul, hBi, hD] at this

namespace Price
variable (P : Price r)

theorem posd {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) : (P.K t).PosDef := by
  have := P.pos.add_posSemidef (P.mono 0 t le_rfl h0 h1)
  rwa [add_sub_cancel] at this

/-- Uniform control of the growth of the price between nearby dates. -/
theorem small {ε : ℝ} (hε : 0 < ε) : ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, ∀ k < n,
    ‖act (P.K (((k + 1 : ℕ) : ℝ) / n) - P.K ((k:ℝ) / n))‖ ≤ ε := by
  have hc : ContinuousOn (fun t => act (P.K t)) (Icc 0 1) := by
    have h1 : Continuous fun M : Matrix (Fin r) (Fin r) ℝ => act M :=
      LinearMap.continuous_of_finiteDimensional ((toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)
    exact h1.comp_continuousOn P.cont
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
  rwa [dist_eq_norm, act, act, ← map_sub] at this
end Price

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- A process with independent Gaussian increments of the covariance of a continuous schedule,
with a mark of law `ρ` and an independent uniform seed known at time zero. -/
structure Flow (C : Clock r) (ρ : Measure Θ) {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) where
  F : Filtration ℝ mΩ
  B : ℝ → Ω → Ev r
  mark : Ω → Θ
  seed : Ω → unitInterval
  adapted : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → Measurable[F t] (B t)
  start_law : μ.map (B 0) = gau (C.S 0)
  start_indep : IndepFun (B 0) (fun ω => (mark ω, seed ω)) μ
  law : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → μ.map (B t - B s) = gau (C.S t - C.S s)
  indep : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ 1 → Indep (MeasurableSpace.comap (B t - B s) inferInstance) (F s) μ
  mark_meas : Measurable[F 0] mark
  mark_law : μ.map mark = ρ
  seed_meas : Measurable[F 0] seed
  seed_law : μ.map seed = volume
  seed_indep : IndepFun mark seed μ

variable {C : Clock r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C ρ μ) (P : Price r) {D : Ω → Ev r}

namespace Flow

/-- Second moments of what is not predicted at a time. -/
def res (D : Ω → Ev r) (t : ℝ) : Mt r := second μ (D - μ[D | Y.F t])

/-- The cost with predictions renewed `n` times. -/
def grid (D : Ω → Ev r) (n : ℕ) : ℝ := frame μ (fun k => P.K ((k:ℝ) / n)) (fun k => Y.F ((k:ℝ) / n)) n D

/-- The cost `K₀ : M(D) + ∫ M(D - E[D | F_t]) : dK_t`, as the infimum of its upper sums. -/
def cost (D : Ω → Ev r) : ℝ := ⨅ n : ℕ, Y.grid P D (n + 1)

/-- The terminal vectors that fit `ν`. -/
def Fits (u : ℝ) (ν : Measure (Joint Θ r)) (D : Ω → Ev r) : Prop :=
  Measurable[Y.F 1] D ∧ MemLp D 2 μ ∧ μ.map (fun ω => (toLp 2 (Y.mark ω, Y.B 1 ω + u • D ω) : Joint Θ r)) = ν

/-- The least cost to fit a law. -/
def least (u : ℝ) (ν : Measure (Joint Θ r)) : ℝ≥0∞ :=
  ⨅ (D : Ω → Ev r) (_ : Y.Fits u ν D), ENNReal.ofReal (Y.cost P D)

theorem res_anti (hD : MemLp D 2 μ) {M : Mt r} (hM : M.PosSemidef) {s t : ℝ} (h : s ≤ t) :
    (M * Y.res D t).trace ≤ (M * Y.res D s).trace := res_mono (Y.F.mono h) (Y.F.le t) hD hM

theorem grid_split (D : Ω → Ev r) (n : ℕ) : Y.grid P D n = (P.K 0 * second μ D).trace +
    ∑ j ∈ Finset.range n, ((P.K (((j + 1 : ℕ) : ℝ) / n) - P.K ((j:ℝ) / n)) * Y.res D ((j:ℝ) / n)).trace := by
  rw [grid, frame]; simp only [Nat.cast_zero, zero_div]; rfl

/-- Renewing predictions inside an interval. -/
theorem cell (hD : MemLp D 2 μ) {a : ℕ → ℝ} (ha : Monotone a) (h0 : 0 ≤ a 0) {m : ℕ} (h1 : a m ≤ 1) :
    ∑ i ∈ Finset.range m, ((P.K (a (i + 1)) - P.K (a i)) * Y.res D (a i)).trace ≤ ((P.K (a m) - P.K (a 0)) * Y.res D (a 0)).trace ∧
    ∀ δ : ℝ, ‖act (P.K (a m) - P.K (a 0))‖ ≤ δ → ((P.K (a m) - P.K (a 0)) * Y.res D (a 0)).trace ≤
      ∑ i ∈ Finset.range m, ((P.K (a (i + 1)) - P.K (a i)) * Y.res D (a i)).trace +
        δ * (((1 : Mt r) * Y.res D (a 0)).trace - ((1 : Mt r) * Y.res D (a m)).trace) := by
  have tel (R : Mt r) : ∑ i ∈ Finset.range m, ((P.K (a (i + 1)) - P.K (a i)) * R).trace = ((P.K (a m) - P.K (a 0)) * R).trace := by
    rw [← Finset.sum_range_sub (fun i => P.K (a i)) m, Finset.sum_mul, Matrix.trace_sum]
  have psd {i : ℕ} (hi : i ∈ Finset.range m) : (P.K (a (i + 1)) - P.K (a i)).PosSemidef :=
    P.mono _ _ (h0.trans (ha (Nat.zero_le i))) (ha (Nat.le_succ i)) ((ha (Finset.mem_range.mp hi)).trans h1)
  constructor
  · rw [← tel]
    exact Finset.sum_le_sum fun i hi => Y.res_anti hD (psd hi) (ha (Nat.zero_le i))
  · intro δ hδ
    have hF := Y.F.mono (ha (Nat.zero_le m))
    have hM : (P.K (a m) - P.K (a 0)).IsHermitian := (P.mono _ _ h0 (ha (Nat.zero_le m)) h1).1
    have b2 := res_split hF (Y.F.le (a m)) hD hM
    have b3 := res_split hF (Y.F.le (a m)) hD (M := 1) isHermitian_one
    have b4 := quad_le ((cond_memLp (Y.F.le (a m)) hD).sub (cond_memLp (Y.F.le (a 0)) hD)) hδ
    have b5 : ((1 : Mt r) * Y.res D (a 0)).trace - ((1 : Mt r) * Y.res D (a m)).trace =
        ((1 : Mt r) * second μ (μ[D | Y.F (a m)] - μ[D | Y.F (a 0)])).trace := by
      show ((1 : Mt r) * second μ (D - μ[D | Y.F (a 0)])).trace - ((1 : Mt r) * second μ (D - μ[D | Y.F (a m)])).trace = _
      rw [b3]; ring
    rw [b5]
    show ((P.K (a m) - P.K (a 0)) * second μ (D - μ[D | Y.F (a 0)])).trace ≤ _
    rw [b2]
    refine add_le_add ?_ b4
    show ((P.K (a m) - P.K (a 0)) * Y.res D (a m)).trace ≤ _
    rw [← tel]
    exact Finset.sum_le_sum fun i hi => Y.res_anti hD (psd hi) (ha (Finset.mem_range.mp hi).le)

theorem split_dates {n m : ℕ} (hm : 0 < m) (j : ℕ) : ((j * m + 0 : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) = (j:ℝ) / n ∧
    ((j * m + m : ℕ) : ℝ) / ((n * m : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) / n := by
  have hm' : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  constructor
  · push_cast; rw [add_zero, mul_div_mul_right _ _ hm']
  · have : (((j * m + m : ℕ)) : ℝ) = ((j + 1 : ℕ) : ℝ) * m := by push_cast; ring
    rw [this, Nat.cast_mul, mul_div_mul_right _ _ hm']

/-- A refined grid costs less, and not much less for a price with small steps. -/
theorem refine (hD : MemLp D 2 μ) {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    Y.grid P D (n * m) ≤ Y.grid P D n ∧
    ∀ δ : ℝ, 0 ≤ δ → (∀ k < n, ‖act (P.K (((k + 1 : ℕ) : ℝ) / n) - P.K ((k:ℝ) / n))‖ ≤ δ) →
      Y.grid P D n ≤ Y.grid P D (n * m) + δ * ((1 : Mt r) * second μ D).trace := by
  have hnm : 0 < n * m := Nat.mul_pos hn hm
  let a (j i : ℕ) : ℝ := ((j * m + i : ℕ) : ℝ) / ((n * m : ℕ) : ℝ)
  have ha (j) : Monotone (a j) := fun i i' h => frac_mono _ (Nat.add_le_add_left h _)
  have h0 (j) : 0 ≤ a j 0 := by positivity
  have h1 {j} (hj : j ∈ Finset.range n) : a j m ≤ 1 := by
    refine (frac_mem hnm ?_).2
    have := Finset.mem_range.mp hj
    calc j * m + m = (j + 1) * m := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ this
  have e (j) := split_dates (n := n) hm j
  have hs : Y.grid P D (n * m) = (P.K 0 * second μ D).trace +
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, ((P.K (a j (i + 1)) - P.K (a j i)) * Y.res D (a j i)).trace := by
    rw [grid_split, sum_range_mul]; rfl
  rw [hs, Y.grid_split P D n]
  constructor
  · refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
    have := (Y.cell P hD (ha j) (h0 j) (h1 hj)).1
    simp only [a] at this ⊢
    rwa [(e j).1, (e j).2] at this
  · intro δ hδ0 hδ
    let g (k : ℕ) : ℝ := ((1 : Mt r) * Y.res D ((k:ℝ) / n)).trace
    have b1 : ∑ j ∈ Finset.range n, δ * (g j - g (j + 1)) ≤ δ * ((1 : Mt r) * second μ D).trace := by
      rw [← Finset.mul_sum, Finset.sum_range_sub']
      refine mul_le_mul_of_nonneg_left ?_ hδ0
      have a1 : g 0 ≤ ((1 : Mt r) * second μ D).trace := res_le (Y.F.le _) hD PosSemidef.one
      have a2 : 0 ≤ g n := quad_nonneg (res_memLp (Y.F.le _) hD) PosSemidef.one
      linarith
    refine (?_ : _ ≤ _).trans (add_le_add le_rfl b1)
    rw [add_assoc, ← Finset.sum_add_distrib]
    refine add_le_add le_rfl (Finset.sum_le_sum fun j hj => ?_)
    have := (Y.cell P hD (ha j) (h0 j) (h1 hj)).2 δ
    simp only [a] at this ⊢
    rw [(e j).1, (e j).2] at this
    exact this (hδ j (Finset.mem_range.mp hj))

/-- Every grid costs at least the first term. -/
theorem first_le_grid (hD : MemLp D 2 μ) (n : ℕ) : (P.K 0 * second μ D).trace ≤ Y.grid P D n := by
  rw [grid_split]
  refine le_add_of_nonneg_right (Finset.sum_nonneg fun j hj => ?_)
  have hj' := Finset.mem_range.mp hj
  have hn : 0 < n := by omega
  exact quad_nonneg (res_memLp (Y.F.le _) hD) (P.mono _ _ (frac_mem hn hj'.le).1 (frac_mono n (Nat.le_succ j)) (frac_mem hn hj').2)

theorem cost_le_grid (hD : MemLp D 2 μ) {n : ℕ} (hn : 0 < n) : Y.cost P D ≤ Y.grid P D n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ciInf_le ⟨_, by rintro _ ⟨k, rfl⟩; exact Y.first_le_grid P hD (k + 1)⟩ k

theorem first_le_cost (hD : MemLp D 2 μ) : (P.K 0 * second μ D).trace ≤ Y.cost P D :=
  le_ciInf fun n => Y.first_le_grid P hD (n + 1)

theorem cost_nonneg (hD : MemLp D 2 μ) : 0 ≤ Y.cost P D := (quad_nonneg hD P.pos.posSemidef).trans (Y.first_le_cost P hD)

/-- **The cost on a grid is within the steps of the price of the cost.** -/
theorem grid_near (hD : MemLp D 2 μ) {n : ℕ} (hn : 0 < n) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ k < n, ‖act (P.K (((k + 1 : ℕ) : ℝ) / n) - P.K ((k:ℝ) / n))‖ ≤ δ) :
    Y.grid P D n ≤ Y.cost P D + δ * ((1 : Mt r) * second μ D).trace := by
  rw [← sub_le_iff_le_add]
  refine le_ciInf fun m => ?_
  have h1 := (Y.refine P hD hn (Nat.succ_pos m)).2 δ hδ0 hδ
  have h2 := (Y.refine P hD (Nat.succ_pos m) hn).1
  rw [Nat.mul_comm] at h2
  have h3 : Y.grid P D (n * m.succ) ≤ Y.grid P D (m + 1) := h2
  linarith

/-- The costs on grids converge to the cost. -/
theorem grid_tendsto (hD : MemLp D 2 μ) : Tendsto (Y.grid P D) atTop (𝓝 (Y.cost P D)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hM : 0 ≤ ((1 : Mt r) * second μ D).trace := quad_nonneg hD PosSemidef.one
  obtain ⟨n₀, h0, h⟩ := P.small (ε := ε / 2 / (((1 : Mt r) * second μ D).trace + 1)) (by positivity)
  refine ⟨n₀, fun n hn => ?_⟩
  have hn' : 0 < n := h0.trans_le hn
  have h1 := Y.grid_near P hD hn' (by positivity) (h n hn)
  have h2 := Y.cost_le_grid P hD hn'
  have h3 : ε / 2 / (((1 : Mt r) * second μ D).trace + 1) * ((1 : Mt r) * second μ D).trace ≤ ε / 2 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-- The price controls the size of a vector. -/
theorem size_le_cost : ∃ c, 0 ≤ c ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {C : Clock r} (Y : Flow C ρ μ)
    (D : Ω → Ev r), MemLp D 2 μ → ((1 : Mt r) * second μ D).trace ≤ c * Y.cost P D := by
  obtain ⟨c, hc, h⟩ := norm_le_form P.pos
  refine ⟨c, hc, fun Y D hD => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Y.first_le_cost P hD) hc)
  rw [trace_second hD, trace_second hD, ← integral_const_mul]
  refine integral_mono (ip_int hD (MemLp.act' hD 1)) ((ip_int hD (MemLp.act' hD _)).const_mul c) fun ω => ?_
  have h1 : act (1 : Mt r) (D ω) = D ω := by rw [act, map_one]; rfl
  simp only
  rw [h1, real_inner_self_eq_norm_sq]; exact h _
end Flow
end Projection.Law
#print axioms Projection.Law.Flow.grid_near
#print axioms Projection.Law.Flow.grid_tendsto
