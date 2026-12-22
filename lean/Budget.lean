import Lower
/-! The budget of a schedule run in unit time is the budget `∫ K : dS` of the schedule. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (S : Sched r)

theorem cov_segment {j : ℕ} (hj : j < S.m) {t : ℝ} (ht : j ≤ t) (ht' : t ≤ j + 1) : S.cov t = S.cov j + (t - j) • S.a j := by
  rw [← sub_eq_iff_eq_add', Sched.cov, Sched.cov, ← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · rw [← sub_smul, part_of_mem (by linarith) (by linarith), sub_self, part_of_le le_rfl, sub_zero]
  · intro i _ hi
    rcases lt_or_gt_of_ne hi with h | h
    · have h2 : (i:ℝ) + 1 ≤ j := by exact_mod_cast h
      rw [part_of_ge (by linarith), part_of_ge (by linarith), sub_self]
    · have h2 : (j:ℝ) + 1 ≤ i := by exact_mod_cast h
      rw [part_of_le (by linarith), part_of_le (by linarith), sub_self]
  · intro h; exact absurd (Finset.mem_range.mpr hj) h

theorem price_deriv {j : ℕ} (hj : j < S.m) {t : ℝ} (ht : (j:ℝ) < t) (ht' : t < j + 1) (M : Mt r) :
    HasDerivAt (fun x => (S.price x * M).trace) (S.lam j * (S.rate j t * M).trace) t := by
  have hc : Continuous fun x => S.lam j * (S.rate j x * M).trace :=
    continuous_const.mul ((S.rate_continuous j).matrix_mul continuous_const).matrix_trace
  have h := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable (j:ℝ) t) hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have h2 := h.add_const ((S.price j * M).trace)
  refine h2.congr_of_eventuallyEq ?_
  filter_upwards [Ioo_mem_nhds ht ht'] with x hx
  rw [S.price_int hj le_rfl hx.1.le hx.2.le M, Matrix.sub_mul, Matrix.trace_sub]; ring

/-- Integration by parts on one segment. -/
theorem segment_parts {j : ℕ} (hj : j < S.m) :
    S.lam j * ∫ t in (j:ℝ)..(j + 1), (S.rate j t * (1 - S.cov t)).trace =
      (∫ t in (j:ℝ)..(j + 1), (S.price t * S.a j).trace) + ((S.price ((j + 1 : ℕ):ℝ) * (1 - S.cov ((j + 1 : ℕ):ℝ))).trace - (S.price j * (1 - S.cov j)).trace) := by
  have hle : (j:ℝ) ≤ j + 1 := by linarith
  have c1 : Continuous fun t => (S.rate j t * (1 - S.cov t)).trace :=
    ((S.rate_continuous j).matrix_mul (continuous_const.sub S.cov_continuous)).matrix_trace
  have c1' : Continuous fun t => S.lam j * (S.rate j t * (1 - S.cov t)).trace := continuous_const.mul c1
  have c2 : Continuous fun t => (S.price t * S.a j).trace := (S.price_continuous.matrix_mul continuous_const).matrix_trace
  have c3 : Continuous fun t => (S.price t * (1 - S.cov t)).trace :=
    (S.price_continuous.matrix_mul (continuous_const.sub S.cov_continuous)).matrix_trace
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hle (f := fun t => (S.price t * (1 - S.cov t)).trace)
    (f' := fun t => S.lam j * (S.rate j t * (1 - S.cov t)).trace - (S.price t * S.a j).trace) c3.continuousOn (fun x hx => ?_)
    ((c1'.sub c2).intervalIntegrable _ _)
  · rw [intervalIntegral.integral_sub (c1'.intervalIntegrable _ _) (c2.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at h
    push_cast; linarith
  · have d1 := price_deriv S hj hx.1 hx.2 (1 - S.cov j)
    have d2 := price_deriv S hj hx.1 hx.2 (S.a j)
    have d3 := d1.sub (((hasDerivAt_id x).sub_const (j:ℝ)).mul d2)
    have e (y : ℝ) (M : Mt r) (h1 : (j:ℝ) ≤ y) (h2 : y ≤ j + 1) :
        (M * (1 - S.cov y)).trace = (M * (1 - S.cov j)).trace - (y - j) * (M * S.a j).trace := by
      rw [cov_segment S hj h1 h2, ← sub_sub, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    refine (d3.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
      rw [e y _ hy.1.le hy.2.le]; rfl
    · rw [e x _ hx.1.le hx.2.le]; simp only [id]; ring

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S}

/-- **The budget in unit time is `∫ K : dS`.** -/
theorem clock_budget (hm : 0 < S.m) (Y : System S (coin r) μ) : budget S.clock S.rated = S.budget := by
  have hB : MemLp (Y.flow.B 1) 2 μ := B_L Y.flow
  have hm' : (0:ℝ) < S.m := by exact_mod_cast hm
  have hres {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ S.m) : Y.res (Y.flow.B 1) t = 1 - S.cov t := by
    have a2 := res_last Y.flow (s := t / S.m) (by positivity) ((div_le_one hm').mpr h1)
    have e : (S.m:ℝ) * (t / S.m) = t := by field_simp
    have a3 : S.clock.S (t / S.m) = S.cov t := congrArg S.cov e
    have a4 : Y.flow.F (t / S.m) = Y.F t := congrArg Y.F e
    rw [Flow.res, a3, a4] at a2
    exact a2
  have hcost : Y.cost (Y.flow.B 1) = (S.price 0).trace + ∑ j ∈ Finset.range S.m,
      ((∫ t in (j:ℝ)..(j + 1), (S.price t * S.a j).trace) + ((S.price ((j + 1 : ℕ):ℝ) * (1 - S.cov ((j + 1 : ℕ):ℝ))).trace - (S.price j * (1 - S.cov j)).trace)) := by
    rw [System.cost, second_last, Matrix.mul_one]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    rw [← segment_parts S hj']
    congr 1
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [uIcc_of_le (by linarith)] at ht
    have h2 : (j:ℝ) + 1 ≤ S.m := by exact_mod_cast hj'
    simp only
    rw [hres ((Nat.cast_nonneg j).trans ht.1) (ht.2.trans h2)]; rfl
  rw [budget_eq Y.flow, Y.flow_cost hm hB, hcost, Finset.sum_add_distrib,
    Finset.sum_range_sub fun j : ℕ => (S.price (j:ℝ) * (1 - S.cov (j:ℝ))).trace, S.cov_last, Nat.cast_zero, S.cov_zero, sub_self, sub_zero, Matrix.mul_one,
    Matrix.mul_zero, Matrix.trace_zero, Sched.budget]
  ring
end Multi
#print axioms Multi.clock_budget
