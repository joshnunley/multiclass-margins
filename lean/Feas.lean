import Load
/-! The threshold formula in terms of possible laws. Every compatible pair is passed at the critical
ratio, and a law on the cones that passes every pair bounds the threshold. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- The negative capped distance to the cone of the label, as a bounded Lipschitz test. -/
def prize (t : ℝ) : Joint (Ev (r + 1)) r → ℝ := glue 1 fun l z => -(1 * chip Δ t l z)

theorem prize_BL (t : ℝ) : BL (1 + 2 * 1) 1 (prize Δ t) := glue_BL zero_le_one zero_le_one (chip_tame Δ t zero_le_one)

theorem prize_tag (t : ℝ) (l : Fin (r + 1)) (z : Ev r) : prize Δ t (toLp 2 (tag l, z)) = -chip Δ t l z :=
  (glue_tag zero_le_one (chip_tame Δ t zero_le_one) l z).trans (by rw [one_mul])

theorem chip_nonneg (t : ℝ) (l : Fin (r + 1)) (z : Ev r) : 0 ≤ chip Δ t l z := le_min zero_le_one (norm_nonneg _)

theorem chip_zero {t : ℝ} {l : Fin (r + 1)} {z : Ev r} : chip Δ t l z = 0 ↔ z ∈ Δ.cone l t := by
  constructor
  · intro h
    have h1 : Δ.push t l z = 0 := by
      rcases min_choice 1 ‖Δ.push t l z‖ with h2 | h2
      · rw [chip, h2] at h; exact absurd h one_ne_zero
      · rw [chip, h2] at h; exact norm_eq_zero.mp h
    have h2 := Δ.near_mem (t := t) (l := l) z
    rwa [Simplex.near, h1, add_zero] at h2
  · intro h
    have h1 := Δ.push_least h z
    rw [sub_self, norm_zero] at h1
    have h2 : ‖Δ.push t l z‖ ^ 2 = 0 := le_antisymm (by nlinarith [sq_nonneg ‖z - Δ.near t l z‖]) (sq_nonneg _)
    have h3 : ‖Δ.push t l z‖ = 0 := by simpa using h2
    rw [chip, h3]; exact min_eq_right zero_le_one

theorem sched_pos (hr : 0 < r) (S : Sched r) : 0 < S.m := by
  rcases Nat.eq_zero_or_pos S.m with h | h
  · have h1 := S.sum
    rw [h, Finset.sum_range_zero] at h1
    have h2 := congrArg Matrix.trace h1
    rw [Matrix.trace_zero, Matrix.trace_one, Fintype.card_fin] at h2
    exact absurd (by exact_mod_cast h2.symm) hr.ne'
  · exact h

section System
variable {S : Sched r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : System S (coin r) μ)

theorem mark_tag : ∀ᵐ ω ∂μ, ∃ i, Y.mark ω = tag i := by
  have h : ∀ᵐ x ∂(μ.map Y.mark), ∃ i, x = tag i := by rw [Y.mark_law]; exact lab_ae fun i => ⟨i, rfl⟩
  exact ae_of_ae_map (Y.mark_meas.mono (Y.F.le _) le_rfl).aemeasurable h

theorem prize_zero {t : ℝ} {D : Ω → Ev r} (hD : Meets Y.flow Δ t D) : ∫ ω, prize Δ t (toLp 2 (Y.mark ω, Y.B S.m ω + D ω)) ∂μ = 0 := by
  refine integral_eq_zero_of_ae ?_
  filter_upwards [mark_tag Y, hD.2.2] with ω ⟨i, hi⟩ h2
  have e : Y.flow.B 1 = Y.B S.m := congrArg Y.B (mul_one _)
  have e2 : Y.flow.mark ω = tag i := hi
  rw [e, e2, lab_tag] at h2
  rw [hi, prize_tag, (chip_zero Δ).mpr h2, neg_zero]; rfl
end System

variable (hr : 0 < r) (W : Systems r (coin r))

/-- At the critical ratio every compatible pair is passed. -/
theorem reward_nonneg {u t : ℝ} (hu : 0 < u) (h : deltaAll Δ hr W t ≤ u ^ 2) (S : Sched r) : 0 ≤ W.reward u (prize Δ t) S := by
  have hm := sched_pos hr S
  have hV := budget_pos (C := S.clock) S.rated hr
  have hroot : (allGame Δ hr W).root t ≤ u := le_of_sq_le_sq h hu.le
  have hp : (trial (W.sys S).flow S.rated Δ hr).price t ≤ u :=
    (le_ciInf fun s => (allGame Δ hr W).below s S t).trans hroot
  have key : ∀ η > 0, -(budget S.clock S.rated * (2 * u * η + η ^ 2) / 2) ≤ W.reward u (prize Δ t) S := by
    intro η hη
    obtain ⟨_, ⟨D, hD, rfl⟩, h1⟩ := exists_lt_of_csInf_lt ((trial (W.sys S).flow S.rated Δ hr).feasible t) (hp.trans_lt (lt_add_of_pos_right u hη))
    rw [div_lt_iff₀ (Real.sqrt_pos.mpr hV)] at h1
    have h2 := pow_le_pow_left₀ (size_nonneg _ _ _) h1.le 2
    rw [size_sq _ _ hD.2.1, mul_pow, Real.sq_sqrt hV.le] at h2
    have hDm : Measurable[(W.sys S).F S.m] D := by
      have h := hD.1
      have e : (W.sys S).flow.F 1 = (W.sys S).F S.m := congrArg (W.sys S).F (mul_one _)
      rwa [e] at h
    have hL : MemLp (u⁻¹ • D) 2 (W.μ S) := hD.2.1.const_smul _
    let A : (W.sys S).Adm := ⟨u⁻¹ • D, hDm.const_smul _, hL⟩
    have h3 := le_ciSup (W.gain_bdd (u := u) (prize_BL Δ t) S) A
    have h4 : (W.sys S).mean u (prize Δ t) (u⁻¹ • D) = 0 := by
      rw [← prize_zero Δ (W.sys S) hD, System.mean]
      refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      simp only [Pi.smul_apply, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
    have h5 : u ^ 2 * (W.sys S).cost (u⁻¹ • D) = (W.sys S).flow.cost S.rated D := by
      rw [← (W.sys S).flow_cost hm hL, cost_smul _ _ hD.2.1, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hu.ne', one_pow, one_mul]
    simp only [A] at h3
    rw [h4] at h3
    rw [Systems.reward, ← clock_budget hm (W.sys S)]
    refine le_trans ?_ (add_le_add le_rfl h3)
    nlinarith
  by_contra hneg
  push Not at hneg
  set x := W.reward u (prize Δ t) S
  set V := budget S.clock S.rated
  have hden : 0 < V * (2 * u + 1) := by positivity
  have hη : 0 < min 1 (-x / (V * (2 * u + 1))) := lt_min one_pos (div_pos (by linarith) hden)
  have h1 := key _ hη
  set η := min 1 (-x / (V * (2 * u + 1)))
  have h2 : η ≤ 1 := min_le_left _ _
  have h3 : η * (V * (2 * u + 1)) ≤ -x := (le_div_iff₀ hden).mp (min_le_right _ _)
  have h4 : V * (2 * u * η + η ^ 2) ≤ η * (V * (2 * u + 1)) := by
    have : η ^ 2 ≤ η := by nlinarith
    nlinarith
  linarith

/-- **A law on the cones that passes every compatible pair bounds the threshold.** -/
theorem all_le_law {u t : ℝ} {ν : Measure (Joint (Ev (r + 1)) r)} (h0 : ∫ x, prize Δ t x ∂ν = 0)
    (h : ∀ S : Sched r, (W.sys S).least u ν ≤ ENNReal.ofReal S.budget) : deltaAll Δ hr W t ≤ u ^ 2 := by
  have : Nonempty (Sched r) := ⟨unitSched r⟩
  rw [deltaAll_eq]
  refine ciSup_le fun S => ?_
  have hm := sched_pos hr S
  have hV := budget_pos (C := S.clock) S.rated hr
  have hVe := clock_budget hm (W.sys S)
  rw [testCost, div_le_iff₀ hV]
  have hbd : BddBelow (range fun D : {D // Meets (W.sys S).flow Δ t D} => (W.sys S).flow.cost S.rated D.1) :=
    ⟨0, by rintro _ ⟨D, rfl⟩; exact (W.sys S).flow.cost_nonneg _ D.2.2.1⟩
  have key : ∀ η > 0, ⨅ D : {D // Meets (W.sys S).flow Δ t D}, (W.sys S).flow.cost S.rated D.1 ≤ u ^ 2 * (budget S.clock S.rated + η) := by
    intro η hη
    have hb := S.budget_nonneg
    have h1 : (W.sys S).least u ν < ENNReal.ofReal (S.budget + η) := (h S).trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
    simp only [System.least, iInf_lt_iff] at h1
    obtain ⟨D, hD, h2⟩ := h1
    have h3 := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h2
    have h4 := fits_integral (W.sys S) hD (prize_BL Δ t)
    rw [h0] at h4
    have hB1 : Measurable ((W.sys S).B S.m) := ((W.sys S).adapted S.m (Nat.cast_nonneg _) le_rfl).mono ((W.sys S).F.le _) le_rfl
    have hD1 : Measurable D := hD.1.mono ((W.sys S).F.le _) le_rfl
    have hM1 : Measurable (W.sys S).mark := (W.sys S).mark_meas.mono ((W.sys S).F.le _) le_rfl
    have hmeas : Measurable fun ω => (toLp 2 ((W.sys S).mark ω, (W.sys S).B S.m ω + u • D ω) : Joint (Ev (r + 1)) r) :=
      (WithLp.prod_continuous_toLp 2 _ (Ev r)).measurable.comp (hM1.prodMk (hB1.add (hD1.const_smul u)))
    have hint : Integrable (fun ω => prize Δ t (toLp 2 ((W.sys S).mark ω, (W.sys S).B S.m ω + u • D ω))) (W.μ S) := by
      refine Integrable.mono' (integrable_const (1:ℝ)) ((prize_BL Δ t).lipschitz.continuous.measurable.comp hmeas).aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs]; exact (prize_BL Δ t).bdd _
    have hneg : 0 ≤ᵐ[W.μ S] fun ω => -prize Δ t (toLp 2 ((W.sys S).mark ω, (W.sys S).B S.m ω + u • D ω)) := by
      filter_upwards [mark_tag (W.sys S)] with ω ⟨i, hi⟩
      rw [hi, prize_tag, neg_neg]; exact chip_nonneg Δ t i _
    have h5 := (integral_eq_zero_iff_of_nonneg_ae hneg hint.neg).mp (by rw [integral_neg, ← h4, neg_zero])
    have hmeet : Meets (W.sys S).flow Δ t (u • D) := by
      refine ⟨?_, hD.2.1.const_smul u, ?_⟩
      · have e : (W.sys S).flow.F 1 = (W.sys S).F S.m := congrArg (W.sys S).F (mul_one _)
        rw [e]; exact hD.1.const_smul u
      · filter_upwards [h5, mark_tag (W.sys S)] with ω h6 ⟨i, hi⟩
        have e : (W.sys S).flow.B 1 = (W.sys S).B S.m := congrArg (W.sys S).B (mul_one _)
        have e2 : (W.sys S).flow.mark ω = tag i := hi
        rw [e, e2, lab_tag]
        rw [hi, prize_tag, neg_neg] at h6
        exact (chip_zero Δ).mp h6
    refine (ciInf_le hbd ⟨u • D, hmeet⟩).trans ?_
    rw [cost_smul _ _ hD.2.1, (W.sys S).flow_cost hm hD.2.1, hVe]
    exact mul_le_mul_of_nonneg_left h3.le (sq_nonneg u)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  refine (key (ε / (u ^ 2 + 1)) (by positivity)).trans ?_
  have h1 : u ^ 2 * (ε / (u ^ 2 + 1)) ≤ ε := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  linarith
end Multi
#print axioms Multi.reward_nonneg
#print axioms Multi.all_le_law
