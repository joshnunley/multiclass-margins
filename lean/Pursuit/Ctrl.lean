import Pursuit.Walk
/-! Vectors built from predictable controls, and the best terminal push as a measurable choice. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]
variable {S : Sched r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem System.mark_at (Y : System S ρ μ) (n k : ℕ) : Measurable[Y.at n k] Y.mark := by
  have h : Measurable[Y.at n 0] Y.mark := by
    have := Y.mark_meas
    have e : ((0:ℕ):ℝ) / n = 0 := by simp
    show Measurable[Y.F (((0:ℕ):ℝ) / n)] Y.mark
    rwa [e]
  exact h.mono (Y.at_mono n (Nat.zero_le k)) le_rfl

/-- A vector built from predictable controls costs at most the controls. -/
theorem System.mix_cost (Y : System S ρ μ) {u : ℝ} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hqq : ∀ k ≤ S.m * n, q k * q k = S.wt n k) {w : ℕ → Ω → Ev r} (hw : ∀ k ≤ S.m * n, Measurable[Y.at n k] (w k))
    (hL : ∀ k ≤ S.m * n, MemLp (w k) 2 μ) :
    Measurable[Y.F S.m] (u⁻¹ • mix q (S.m * n) w) ∧ MemLp (u⁻¹ • mix q (S.m * n) w) 2 μ ∧
      u ^ 2 * Y.cost (u⁻¹ • mix q (S.m * n) w) ≤ ∑ i ∈ Finset.range (S.m * n + 1), ∫ ω, ‖w i ω‖ ^ 2 ∂μ := by
  obtain ⟨h1, h2, h3⟩ := mix_frame (μ := μ) (Y.at_mono n) (Y.at_le n) hq
    (fun k hk => by rw [S.root_tail hn hqq hk]; exact (S.inv_pos _).isUnit) hw hL
  rw [Y.frame_grid hn hqq] at h3
  have hD : MemLp (u⁻¹ • mix q (S.m * n) w) 2 μ := h2.const_smul _
  refine ⟨?_, hD, ?_⟩
  · have h4 : Measurable[Y.F S.m] (mix q (S.m * n) w) := by
      have : Measurable[Y.F (((S.m * n : ℕ) : ℝ) / n)] (mix q (S.m * n) w) := h1
      rwa [S.last_date hn] at this
    exact h4.const_smul _
  · have h4 := mul_le_mul_of_nonneg_left (Y.cost_le_grid hD hn) (sq_nonneg u)
    have h5 : u ^ 2 * Y.grid (u⁻¹ • mix q (S.m * n) w) n = Y.grid (mix q (S.m * n) w) n := by
      rw [System.grid, System.grid, ← frame_smul, smul_smul, mul_inv_cancel₀ hu, one_smul]
    rw [h5] at h4
    exact h4.trans h3

/-- The same with the weights on the controls. -/
theorem System.wt_cost (Y : System S ρ μ) {u : ℝ} (hu : u ≠ 0) {n : ℕ} (hn : 0 < n) {v : ℕ → Ω → Ev r}
    (hv : ∀ k ≤ S.m * n, Measurable[Y.at n k] (v k)) (hL : ∀ k ≤ S.m * n, MemLp (v k) 2 μ) :
    Measurable[Y.F S.m] (u⁻¹ • mix (S.wt n) (S.m * n) v) ∧ MemLp (u⁻¹ • mix (S.wt n) (S.m * n) v) 2 μ ∧
      u ^ 2 * Y.cost (u⁻¹ • mix (S.wt n) (S.m * n) v) ≤
        ∑ i ∈ Finset.range (S.m * n), S.fl n i * ∫ ω, ⟪v i ω, act (S.fb n i) (v i ω)⟫ ∂μ +
          ∫ ω, ⟪v (S.m * n) ω, act S.final (v (S.m * n) ω)⟫ ∂μ := by
  choose q hq hqq using fun k => sq_tilt (S.wt_psd n k)
  let w (i : ℕ) (ω : Ω) : Ev r := act (q i) (v i ω)
  have e1 : mix (S.wt n) (S.m * n) v = mix q (S.m * n) w := by
    funext ω
    refine Finset.sum_congr rfl fun i _ => ?_
    show act (S.wt n i) (v i ω) = act (q i) (act (q i) (v i ω))
    rw [← act_mul, hqq]
  have h := Y.mix_cost hu hn hq (fun k _ => hqq k) (w := w) (fun k hk => (act (q k)).continuous.measurable.comp (hv k hk))
    fun k hk => MemLp.act' (hL k hk) _
  rw [e1]
  refine ⟨h.1, h.2.1, h.2.2.trans (le_of_eq ?_)⟩
  have e2 (i : ℕ) (ω : Ω) : ‖w i ω‖ ^ 2 = ⟪v i ω, act (S.wt n i) (v i ω)⟫ := by
    rw [← real_inner_self_eq_norm_sq, act_symm (hq i), ← act_mul, hqq]
  simp_rw [e2]
  rw [Finset.sum_range_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i hi => ?_
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only
    rw [Sched.wt, if_pos (Finset.mem_range.mp hi), act_smul, inner_smul_right]
  · rw [Sched.wt, if_neg (lt_irrefl _)]
end Projection.Law
#print axioms Projection.Law.System.wt_cost
