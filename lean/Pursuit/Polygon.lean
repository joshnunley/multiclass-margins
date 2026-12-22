import Pursuit.Lost
import Pursuit.Cooled
import Pursuit.Exists
/-! Piecewise linear schedules with compatible prices as continuous schedules with continuous prices. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

namespace Sched
variable (S : Sched r)

theorem cov_continuous : Continuous S.cov := by
  unfold cov
  exact continuous_finsetSum _ fun j _ => (part_continuous.comp (continuous_id.sub continuous_const)).smul continuous_const

theorem cov_zero : S.cov 0 = 0 := by
  rw [cov]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [part_of_le (by have : (0:ℝ) ≤ j := Nat.cast_nonneg j; linarith), zero_smul]

theorem cov_last : S.cov S.m = 1 := by
  rw [cov, ← S.sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have : (j:ℝ) + 1 ≤ S.m := by exact_mod_cast Finset.mem_range.mp hj
  rw [part_of_ge (by linarith), one_smul]

theorem price_mono {s t : ℝ} (h : s ≤ t) : (S.price t - S.price s).PosSemidef := by
  refine inv_sub_psd (S.inv_pos t) ?_
  rw [inv, inv, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  refine posSemidef_sum _ fun j _ => ?_
  rw [← sub_smul, ← mul_sub]
  refine (S.psd j).smul (mul_nonneg (S.nonneg j) ?_)
  have := part_mono (sub_le_sub_right h (j:ℝ))
  linarith

/-- The schedule run in unit time. -/
def clock : Clock r where
  S t := S.cov (S.m * t)
  root := by rw [mul_zero, S.cov_zero]; exact PosSemidef.zero
  last := by rw [mul_one]; exact S.cov_last
  mono _ _ _ h _ := S.cov_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  cont := (S.cov_continuous.comp (continuous_const.mul continuous_id)).continuousOn

/-- The price run in unit time. -/
def rated : Price r where
  K t := S.price (S.m * t)
  pos := S.price_pos _
  mono _ _ _ h _ := S.price_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  cont := (S.price_continuous.comp (continuous_const.mul continuous_id)).continuousOn
end Sched

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : System S ρ μ)

theorem time_mem {m : ℕ} {t : ℝ} (h1 : t ≤ 1) : (m:ℝ) * t ≤ m := mul_le_of_le_one_right (Nat.cast_nonneg _) h1

/-- The process run in unit time. -/
def System.flow : Flow S.clock ρ μ where
  F := { seq := fun t => Y.F (S.m * t)
         mono' := fun _ _ h => Y.F.mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
         le' := fun _ => Y.F.le _ }
  B t := Y.B (S.m * t)
  mark := Y.mark
  seed := Y.seed
  adapted t h0 h1 := Y.adapted _ (by positivity) (time_mem h1)
  start_law := by
    show μ.map (Y.B (S.m * 0)) = gau (S.cov (S.m * 0))
    rw [mul_zero, Y.start, S.cov_zero, gau_zero]
    exact (Measure.map_const μ (0 : Ev r)).trans (by simp)
  start_indep := by
    show IndepFun (Y.B (S.m * 0)) _ μ
    rw [mul_zero, Y.start]; exact indepFun_const_left (0 : Ev r) _
  law s t h0 h h1 := Y.law _ _ (by positivity) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (time_mem h1)
  indep s t h0 h h1 := Y.indep _ _ (by positivity) (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) (time_mem h1)
  mark_meas := by show Measurable[Y.F (S.m * 0)] _; rw [mul_zero]; exact Y.mark_meas
  mark_law := Y.mark_law
  seed_meas := by show Measurable[Y.F (S.m * 0)] _; rw [mul_zero]; exact Y.seed_meas
  seed_law := Y.seed_law
  seed_indep := Y.seed_indep

variable (hm : 0 < S.m) {D : Ω → Ev r}
include hm

theorem System.flow_grid (D : Ω → Ev r) (n : ℕ) : Y.flow.grid S.rated D (S.m * n) = Y.grid D n := by
  have hm' : (S.m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e (k : ℕ) : (S.m:ℝ) * ((k:ℝ) / ((S.m * n : ℕ) : ℝ)) = (k:ℝ) / n := by
    rw [Nat.cast_mul, ← mul_div_assoc, mul_div_mul_left _ _ hm']
  have e1 : (fun k : ℕ => S.rated.K ((k:ℝ) / ((S.m * n : ℕ) : ℝ))) = fun k : ℕ => S.price ((k:ℝ) / n) := by
    funext k; exact congrArg S.price (e k)
  have e2 : (fun k : ℕ => Y.flow.F ((k:ℝ) / ((S.m * n : ℕ) : ℝ))) = Y.at n := by
    funext k; exact congrArg Y.F (e k)
  rw [Flow.grid, System.grid, e1, e2]

/-- The two costs agree. -/
theorem System.flow_cost (hD : MemLp D 2 μ) : Y.flow.cost S.rated D = Y.cost D := by
  have h1 : Tendsto (fun n : ℕ => Y.flow.grid S.rated D (S.m * n)) atTop (𝓝 (Y.flow.cost S.rated D)) :=
    (Y.flow.grid_tendsto S.rated hD).comp (tendsto_id.const_mul_atTop' hm)
  have h2 : Tendsto (Y.grid D) atTop (𝓝 (Y.cost D)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨n₀, h0, h⟩ := Y.grid_le_cost hD (half_pos hε)
    refine ⟨n₀, fun n hn => ?_⟩
    have a1 := h n hn
    have a2 := Y.cost_le_grid hD (h0.trans_le hn)
    rw [Real.dist_eq, abs_of_nonneg (by linarith)]
    linarith
  simp_rw [Y.flow_grid hm] at h1
  exact tendsto_nhds_unique h1 h2

omit hm in
theorem System.flow_fits (u : ℝ) (ν : Measure (Joint Θ r)) (D : Ω → Ev r) : Y.flow.Fits u ν D ↔ Y.Fits u ν D := by
  show (Measurable[Y.F (S.m * 1)] D ∧ MemLp D 2 μ ∧ μ.map (fun ω => (toLp 2 (Y.mark ω, Y.B (S.m * 1) ω + u • D ω) : Joint Θ r)) = ν) ↔ _
  rw [mul_one]; rfl

/-- The two least costs agree. -/
theorem System.flow_least (u : ℝ) (ν : Measure (Joint Θ r)) : Y.flow.least S.rated u ν = Y.least u ν := by
  refine iInf_congr fun D => iInf_congr_Prop (Y.flow_fits u ν D) fun h => ?_
  rw [Y.flow_cost hm h.2.1]

/-- **Equation (20)** for the costs in Theorem 7, at one schedule and compatible price. -/
theorem System.least_lost {u : ℝ} (hu : u ≠ 0) {ν' : ℕ → ProbabilityMeasure (Joint Θ r)} {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Tendsto ν' atTop (𝓝 ν)) {E : Mt r}
    (hE : Tendsto (fun j => second (ν' j : Measure (Joint Θ r)) fun z => z.snd) atTop (𝓝 (second (ν : Measure (Joint Θ r)) (fun z => z.snd) + E))) :
    Y.least u (ν : Measure (Joint Θ r)) + ENNReal.ofReal ((u ^ 2)⁻¹ * (S.price 0 * E).trace) ≤
      liminf (fun j => Y.least u (ν' j : Measure (Joint Θ r))) atTop := by
  have h := Projection.Law.least_lost (fun _ => Y.flow) Y.flow S.rated (fun _ _ _ => tendsto_const_nhds) hu hν hE
  have e : S.rated.K 0 = S.price 0 := congrArg S.price (mul_zero _)
  simp_rw [Y.flow_least hm, e] at h
  exact h

/-- The least cost at one schedule and compatible price is lower semicontinuous. -/
theorem System.least_lsc {u : ℝ} (hu : u ≠ 0) {ν' : ℕ → ProbabilityMeasure (Joint Θ r)} {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Tendsto ν' atTop (𝓝 ν)) : Y.least u (ν : Measure (Joint Θ r)) ≤ liminf (fun j => Y.least u (ν' j : Measure (Joint Θ r))) atTop := by
  have h := Projection.Law.least_lsc (fun _ => Y.flow) Y.flow S.rated (fun _ _ _ => tendsto_const_nhds) hu hν
  simp_rw [Y.flow_least hm] at h
  exact h
end Projection.Law
#print axioms Projection.Law.System.flow_least
#print axioms Projection.Law.System.least_lost
#print axioms Projection.Law.System.least_lsc
