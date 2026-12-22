import Pursuit.Series
/-! **Limits of the overlap arrays of a sequence of finite systems.** The relative errors of all
perturbations tend to zero in mean. Along every sequence of sizes on which they tend to zero, the
overlap arrays have a synchronized limit, with the law of the tree overlap that was put in. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign Projection.Ordered

variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ}
namespace Series
variable {Θ : Type} [MeasurableSpace Θ] (S : Series r s Θ)

theorem sys_meas (N : ℕ) : Measurable fun q : (Θ × ((Fin (S.M N) → S.Y N) × Coef (S.Marks N) k)) × S.U N => (S.sys N q.1.1).B q.1.2.1 q.1.2.2 q.2 := by
  have a : Measurable fun m : Coef (S.Marks N) k => (fun i x => m i (.inl x) : Coef (S.ι N) k) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun x => (measurable_pi_apply _).comp (measurable_pi_apply i)
  exact (S.meas N).comp ((measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk (a.comp measurable_fst.snd.snd))).prodMk measurable_snd)

theorem err_meas [Nonempty Θ] (e N : ℕ) : Measurable (S.err e N) := by
  unfold err
  split_ifs with h
  · obtain ⟨θ₀⟩ := ‹Nonempty Θ›
    have a := (S.sys N θ₀).miss_meas (S.tr N) (S.ρ N) (S.ν N) (ψ := S.field N) (S.sys N) (S.sys_meas N) (fun _ => rfl) ⟨e, h⟩
    have b : Measurable fun w : Θ × (ℕ → ℝ) => (w.1, fun j : Fin (N + 1) => w.2 j) :=
      measurable_fst.prodMk (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_snd)
    have c := a.comp b
    simp only [Function.comp_def] at c
    exact c.const_mul _
  · exact measurable_const

/-- The bound for the relative error. -/
def rate (e : ℕ) (a : ℝ) (N : ℕ) : ℝ :=
  (S.g N)⁻¹ * (4 * √(S.g N * heft r s e) + 3 * (2 * (exists_trees S.h0 S.h1 S.hm).choose + 6 * S.b N + 30 * √(S.g N)) / a + 10 * (S.g N * heft r s e) * a)

theorem err_at (e N : ℕ) (θ : Θ) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) : ∫⁻ x, S.err e N (θ, x) ∂amps ≤ ENNReal.ofReal (S.rate e a N) := by
  unfold err
  split_ifs with h
  · have g0 := S.g_pos N
    have m := (S.sys N θ).miss_mean (S.tr N) (S.ρ N) (S.ν N) S.h0 (S.M_pos N) (S.whole N) (fun j : Fin (N + 1) => (j:ℕ)) Fin.val_injective ⟨e, h⟩ (S.V_pos N _)
      (L₁ := 5 * √(S.g N)) (fun x hx u => by
        refine ((S.sys N θ).root_len x u).trans ?_
        rw [show (5:ℝ) * √(S.g N) = √(25 * S.g N) by rw [Real.sqrt_mul (by norm_num), show (25:ℝ) = 5 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        have b : ∑ j, x j ^ 2 * S.V N j ≤ ∑ j, 9 * S.V N j := Finset.sum_le_sum fun j _ => by
          have := hx j
          exact mul_le_mul_of_nonneg_right (by nlinarith [this.1, this.2]) (S.V_pos N j).le
        rw [← Finset.mul_sum] at b
        have v := S.V_sum N
        change ∑ j, x j ^ 2 * S.V N j ≤ _
        linarith) ha ha'
    have mm := ((S.sys N θ).miss_meas_one (S.tr N) (S.ρ N) (S.ν N) (ψ := S.field N) ⟨e, h⟩).comp (measurable_pi_lambda (fun (x : ℕ → ℝ) (j : Fin (N + 1)) => x j) fun j => measurable_pi_apply _)
    simp only [Function.comp_def] at mm
    rw [lintegral_const_mul _ mm]
    refine (mul_le_mul_right m _).trans ?_
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr g0.le), rate]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr g0.le))
    rw [show (S.tr N).noise = _ from tree_noise S.h0 S.h1 S.hm _]
    refine add_le_add (add_le_add le_rfl (div_le_div_of_nonneg_right ?_ ha.le)) le_rfl
    have z := S.size N θ
    have z1 := mul_nonneg (S.core N θ).r_pos.le (Real.sqrt_nonneg (S.M N))
    change 3 * (2 * _ + 3 * ((S.core N θ).r * √(S.M N)) + 6 * ((S.core N θ).L + 5 * √(S.g N))) ≤ _
    linarith
  · simp

theorem rate_tendsto (e : ℕ) (a : ℝ) : Tendsto (S.rate e a) atTop (𝓝 (10 * heft r s e * a)) := by
  have g1 := S.grow.inv_tendsto_atTop
  have g2 := (Real.tendsto_sqrt_atTop.comp S.grow).inv_tendsto_atTop
  have t : Tendsto (fun N => 4 * √(heft r s e) * (√(S.g N))⁻¹ + 3 / a * (2 * (exists_trees S.h0 S.h1 S.hm).choose * (S.g N)⁻¹ + 6 * (S.b N / S.g N) + 30 * (√(S.g N))⁻¹) + 10 * heft r s e * a) atTop
      (𝓝 (4 * √(heft r s e) * 0 + 3 / a * (2 * (exists_trees S.h0 S.h1 S.hm).choose * 0 + 6 * 0 + 30 * 0) + 10 * heft r s e * a)) :=
    ((g2.const_mul _).add ((((g1.const_mul _).add (S.small.const_mul _)).add (g2.const_mul _)).const_mul _)).add tendsto_const_nhds
  have z : 4 * √(heft r s e) * 0 + 3 / a * (2 * (exists_trees S.h0 S.h1 S.hm).choose * 0 + 6 * 0 + 30 * 0) + 10 * heft r s e * a = 10 * heft r s e * a := by ring
  rw [z] at t
  refine t.congr fun N => ?_
  have g0 := S.g_pos N
  have q : (S.g N)⁻¹ * √(S.g N) = (√(S.g N))⁻¹ := by
    have := Real.mul_self_sqrt g0.le
    have h' := (Real.sqrt_pos.mpr g0).ne'
    field_simp
    rw [sq]; exact this
  have q' : (S.g N)⁻¹ * S.g N = 1 := inv_mul_cancel₀ g0.ne'
  rw [rate, Real.sqrt_mul g0.le, ← q]
  linear_combination (-(10 * heft r s e * a)) * q'

/-- **The errors tend to zero in mean.** -/
theorem err_tendsto [Nonempty Θ] (τ : Measure Θ) [IsProbabilityMeasure τ] (e : ℕ) : Tendsto (fun N => ∫⁻ w, S.err e N w ∂τ.prod amps) atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ ε := by
    by_cases h : ε = ∞
    · exact ⟨1, one_pos, by rw [h]; exact le_top⟩
    · exact ⟨ε.toReal, ENNReal.toReal_pos hε.ne' h, ENNReal.ofReal_toReal_le⟩
  set a := min (1 / 2) (δ / 20) with ha
  have a0 : 0 < a := lt_min (by norm_num) (by positivity)
  have l : 10 * heft r s e * a < δ := by
    have p : heft r s e ≤ 1 := (heft_le e).trans (pow_le_one₀ (by norm_num) (by norm_num))
    have : a ≤ δ / 20 := min_le_right _ _
    have : heft r s e * a ≤ 1 * a := mul_le_mul_of_nonneg_right p a0.le
    linarith
  filter_upwards [(S.rate_tendsto e a).eventually (gt_mem_nhds l)] with N hN
  rw [lintegral_prod _ (S.err_meas e N).aemeasurable]
  refine (lintegral_mono fun θ => S.err_at e N θ a0 (min_le_left _ _)).trans ?_
  simp only [lintegral_const, measure_univ, mul_one]
  exact (ENNReal.ofReal_le_ofReal hN.le).trans hδ'

variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

theorem defect_err {e N : ℕ} (h : e < N + 1) {w : Θ × (ℕ → ℝ)} (hw : ∀ i, w.2 i ∈ Ioc (1:ℝ) 2) {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block r) →ᵇ ℝ) :
    ENNReal.ofReal |defect (S.law N w : Measure (Sheet (Block r))) (mono (names r s e).1) i f| ≤ ENNReal.ofReal (‖f‖ * (peak s (names r s e).1 * (heft r s e)⁻¹)) * S.err e N w := by
  have d := (S.sys N w.1).defect_le (S.tr N) (S.ρ N) (S.ν N) (S.whole N) (S.fr N w.1) (fun j => w.2 j) ⟨e, h⟩ (hw _) i f
  refine d.trans (le_of_eq ?_)
  have g0 := S.g_pos N
  have p0 := (names r s e).2
  have w0 := heft_pos (r := r) (s := s) e
  rw [err, dif_pos h, ← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg (norm_nonneg _) (mul_nonneg p0.le (inv_nonneg.mpr w0.le)))]
  congr 2
  change ‖f‖ / (S.g N * heft r s e / peak s (names r s e).1) = _
  field_simp

/-- **Limits of the overlap arrays.** -/
theorem exists_limit {w : Θ × (ℕ → ℝ)} (hw : ∀ i, w.2 i ∈ Ioc (1:ℝ) 2) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    (h : ∀ e, Tendsto (fun n => S.err e (φ n) w) atTop (𝓝 0)) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ μ : ProbabilityMeasure (Sheet (Block r)), Tendsto (fun n => S.law (φ (ψ n)) w) atTop (𝓝 μ) ∧
      Sync (μ : Measure (Sheet (Block r))) := by
  obtain ⟨μ, ψ, hψ, t⟩ := compact (m := fun n => S.law (φ n) w) fun n => S.law_shape _ _
  refine ⟨ψ, hψ, μ, t, Sync.limit t (fun n => S.law_shape _ _) fun l n i f => ?_⟩
  by_cases hl : 0 < peak s l
  · obtain ⟨e, he⟩ := names_all (⟨l, hl⟩ : Good r s)
    have big : ∀ᶠ n in atTop, e < φ (ψ n) + 1 := ((hφ.comp hψ.tendsto_atTop).eventually_ge_atTop e).mono fun n hn => Nat.lt_succ_of_le hn
    have z := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (‖f‖ * (peak s (names r s e).1 * (heft r s e)⁻¹))) ((h e).comp hψ.tendsto_atTop) (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at z
    have u : Tendsto (fun n => ENNReal.ofReal |defect (S.law (φ (ψ n)) w : Measure (Sheet (Block r))) (mono l) i f|) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds z (Eventually.of_forall fun _ => bot_le) (big.mono fun n hn => ?_)
      have e1 : mono l = mono (names r s e).1 := by rw [he]
      rw [e1]
      exact S.defect_err hn hw i f
    have v := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp u
    simp only [Function.comp_def, ENNReal.toReal_ofReal (abs_nonneg _), ENNReal.toReal_zero] at v
    exact (tendsto_zero_iff_abs_tendsto_zero _).mpr v
  · refine tendsto_const_nhds.congr fun n => ?_
    exact ((S.sys _ w.1).dull (S.tr _) (S.ρ _) (S.ν _) S.h0 S.hm (S.F_meas _) (S.unit _) _ hl i f).symm
end Series
end Projection.Gibbs
#print axioms Projection.Gibbs.Series.err_tendsto
#print axioms Projection.Gibbs.Series.exists_limit
