import Pursuit.Settle
/-! **Selection of the limit paths.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y]
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- The limit path `q` of the overlaps and the limit path `p` of the response of a row. -/
structure Settled (T : March r X Y) (μ : ProbabilityMeasure (Sheet (Block r))) (q p : ℝ → Mat r) (C : ∀ n, Fin (T.k n + 1) → Mat r) : Prop where
  track : Track T.law μ q
  cov : ∀ n, ∀ d ≤ T.k n, trail (C n) d = onto (T.s n) (T.mid q) d
  full : ∀ n, ∑ l, C n l * (C n l)ᵀ = 1
  dev : Tendsto (fun n => (T.S n).dev (T.E n) (C n)) atTop (𝓝 0)
  path : Path p
  mono : Monotone p
  right : Right p
  pos : ∀ x, 0 ≤ p x
  le : ∀ x, ‖p x‖ ≤ Fintype.card r * (T.h.L * T.h.L)
  resp : ∀ᵐ x ∂uniform, Tendsto (fun n => (T.S n).hat (C n) (passed (T.s n) x)) atTop (𝓝 (p x))

theorem trace_entry {A : Mat r} {K : ℝ} (h : ∀ i j, |A i j| ≤ K) : A.trace ≤ Fintype.card r * K := by
  refine (Finset.sum_le_sum fun i _ => (le_abs_self _).trans (h i i)).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem March.hat_props (T : March r X Y) (n : ℕ) (C : Fin (T.k n + 1) → Mat r) : (∀ d, 0 ≤ (T.S n).hat C d) ∧ Monotone ((T.S n).hat C) ∧ ∀ d, ‖(T.S n).hat C d‖ ≤ Fintype.card r * (T.h.L * T.h.L) := by
  obtain ⟨a, b⟩ := hatOf_order (T.S n).ν (T.h0 n) (T.S n).h (fun α l β => C l α β)
  refine ⟨a, b, fun d => (Pressure.norm_trace (a d)).trans (trace_entry fun i j => ?_)⟩
  have := hatOf_entry (T.S n).ν (T.h0 n) (T.S n).h (fun α l β => C l α β) d i j
  exact this.trans (le_of_eq (by rw [T.pot n]))

/-- **Limit paths exist along a subsequence.** -/
theorem March.settle (T : March r X Y) (H : ∀ (l : List (Name r)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ), Tendsto (fun j => defect (T.law j : Measure (Sheet (Block r))) (Bulk.mono l) i f) atTop (𝓝 0)) :
    ∃ (φ : ℕ → ℕ) (hφ : StrictMono φ) (μ : ProbabilityMeasure (Sheet (Block r))) (q p : ℝ → Mat r) (C : ∀ n, Fin ((T.sub hφ).k n + 1) → Mat r), Settled (T.sub hφ) μ q p C := by
  obtain ⟨φ, hφ, μ, q, tr⟩ := exists_track (fun n => (T.S n).sheet_shape (T.h1 n) (T.E n)) H T.aged.near fun n => T.aged.law n 0 1 (by decide)
  have tr' : Track (T.sub hφ).law μ q := tr
  obtain ⟨C, c1, c2⟩ := exists_cov tr'
  have d := dev_small tr' c1
  -- the response
  obtain ⟨χ, hχ, p, h1, h2, h3, h4, h5, h6⟩ := helly (f := fun n x => ((T.sub hφ).S n).hat (C n) (passed ((T.sub hφ).s n) x))
    (fun n => ((T.sub hφ).hat_props n (C n)).2.1.comp (passed_mono _)) (fun n x => ((T.sub hφ).hat_props n (C n)).1 _) (fun n x => ((T.sub hφ).hat_props n (C n)).2.2 _)
  have lim : Tendsto ((T.sub hφ).law ∘ χ) atTop (𝓝 μ) := tr'.lim.comp hχ.tendsto_atTop
  exact ⟨φ ∘ χ, hφ.comp hχ, μ, q, p, fun n => C (χ n), ⟨lim, tr.path, tr.mono, tr.right, tr.pos, tr.cap, tr.edge, tr.clock, tr.tri⟩, fun n => c1 (χ n), fun n => c2 (χ n),
    d.comp hχ.tendsto_atTop, h1, h2, h3, h4, h5, h6⟩

namespace Settled
variable {T : March r X Y} {μ : ProbabilityMeasure (Sheet (Block r))} {q p : ℝ → Mat r} {C : ∀ n, Fin (T.k n + 1) → Mat r} (Z : Settled T μ q p C)

/-- The path in the limit equation. -/
def _root_.Projection.Gibbs.March.mix (T : March r X Y) (p : ℝ → Mat r) : ℝ → Mat r := (1 - Real.sin T.θ ^ 2) • T.a + Real.sin T.θ ^ 2 • T.α • p

include Z
theorem mix_ok (hα : 0 ≤ T.α) : Path (T.mix p) ∧ Monotone (T.mix p) ∧ Right (T.mix p) ∧ (∀ x, 0 ≤ T.mix p x) ∧ ∃ K, ∀ x, ‖T.mix p x‖ ≤ K := by
  have s0 := sq_nonneg (Real.sin T.θ)
  have c0 : 0 ≤ 1 - Real.sin T.θ ^ 2 := by linarith [Real.sin_sq_le_one T.θ]
  have K1 (x : ℝ) : ‖T.mix p x‖ ≤ (1 - Real.sin T.θ ^ 2) * T.K + Real.sin T.θ ^ 2 * (T.α * (Fintype.card r * (T.h.L * T.h.L))) := by
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg c0]; exact mul_le_mul_of_nonneg_left (T.a_le x) c0
    · rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg s0, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Z.le x) hα) s0
  refine ⟨⟨(T.a_path.meas.const_smul _).add ((Z.path.meas.const_smul _).const_smul _), _, (norm_nonneg _).trans (K1 0), fun x _ => K1 x⟩, fun x y h => ?_, fun t ht => ?_, fun x => ?_, _, K1⟩
  · exact add_le_add (smul_le_smul_of_nonneg_left (T.a_mono h) c0) (smul_le_smul_of_nonneg_left (smul_le_smul_of_nonneg_left (Z.mono h) hα) s0)
  · exact ((T.a_right t ht).const_smul _).add (((Z.right t ht).const_smul _).const_smul _)
  · exact add_nonneg (smul_nonneg c0 (T.a_pos x)) (smul_nonneg s0 (smul_nonneg hα (Z.pos x)))

/-- **Convergence of the path in front of the overlaps.** -/
theorem tug_tendsto : ∀ᵐ x ∂uniform, Tendsto (fun n => (T.S n).tug (T.E n) (C n) (passed (T.s n) x)) atTop (𝓝 (T.mix p x)) := by
  filter_upwards [Z.resp, path_cont T.a_mono T.a_pos, inside] with x h1 h2 h3
  have t1 : Tendsto (fun n => ((T.S n).hat (C n) (passed (T.s n) x))ᵀ) atTop (𝓝 (p x)) := by
    have e : (p x)ᵀ = p x := by simpa using (nonneg_iff_posSemidef.mp (Z.pos x)).isHermitian.eq
    have := (continuous_id.matrix_transpose.tendsto (p x)).comp h1
    simp only [id] at this
    rwa [e] at this
  have t2 : Tendsto (fun n => trail (T.S n).P.A (passed (T.s n) x)) atTop (𝓝 (T.a x)) := by
    refine (h2.tendsto.comp (T.near.shrink x h3)).congr fun n => ?_
    rw [T.hA n _ (passed_le _ _)]; rfl
  have t := ((T.rate.const_mul (Real.sin T.θ ^ 2)).smul t1).add (t2.const_smul (Real.cos T.θ ^ 2))
  have e : (Real.sin T.θ ^ 2 * T.α) • p x + Real.cos T.θ ^ 2 • T.a x = T.mix p x := by
    rw [March.mix, Pi.add_apply, Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, smul_smul, Real.cos_sq', add_comm]
  rw [e] at t
  refine t.congr fun n => ?_
  rw [Scene.tug, T.angle n]

/-- A bound for this path. -/
theorem tug_le : ∃ K, ∀ n, ∀ d ≤ T.k n, ‖(T.S n).tug (T.E n) (C n) d‖ ≤ K := by
  obtain ⟨R, hR⟩ := T.rate.bddAbove_range
  have hR' (n : ℕ) : ((T.E n).card : ℝ) / T.D n ≤ R := hR ⟨n, rfl⟩
  have c (n : ℕ) : (0:ℝ) ≤ ((T.E n).card : ℝ) / T.D n := by positivity
  have L0 := mul_self_nonneg T.h.L
  refine ⟨R * (Fintype.card r * (T.h.L * T.h.L)) + T.K, fun n d hd => (norm_add_le _ _).trans (add_le_add ?_ ?_)⟩
  · rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (c n))]
    have a : ‖((T.S n).hat (C n) d)ᵀ‖ ≤ Fintype.card r * (T.h.L * T.h.L) := by
      have e : ((T.S n).hat (C n) d)ᵀ = (T.S n).hat (C n) d := (hatOf_props (T.S n).ν (T.h0 n) (T.S n).h (fun α l β => C n l α β) d).1
      rw [e]; exact (T.hat_props n (C n)).2.2 d
    refine mul_le_mul ?_ a (norm_nonneg _) ((c n).trans (hR' n))
    exact ((mul_le_mul_of_nonneg_right (Real.sin_sq_le_one _) (c n)).trans (one_mul _).le).trans (hR' n)
  · rw [norm_smul, Real.norm_of_nonneg (sq_nonneg _), T.hA n d hd]
    exact ((mul_le_mul_of_nonneg_right (Real.cos_sq_le_one _) (norm_nonneg _)).trans (one_mul _).le).trans (T.a_le _)
end Settled
end Projection.Gibbs
#print axioms Projection.Gibbs.March.settle
#print axioms Projection.Gibbs.Settled.tug_tendsto
