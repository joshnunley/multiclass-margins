import Pursuit.Push
/-! A measurable choice of a nearly best push. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix TopologicalSpace
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {C : Mt r} {H : Joint Θ r → ℝ} {L B : ℝ}

theorem gain_cont (hH : BL L B H) (v : Ev r) : Continuous fun w => gain C H w v := by
  have := hH.lipschitz.continuous
  unfold gain; fun_prop

theorem gain_cont' (hH : BL L B H) (w : Joint Θ r) : Continuous fun v => gain C H w v := by
  have h1 := hH.lipschitz.continuous
  have h2 : Continuous fun v : Ev r => (toLp 2 ((0:Θ), act C v) : Joint Θ r) :=
    (WithLp.prod_continuous_toLp 2 Θ (Ev r)).comp (continuous_const.prodMk (act C).continuous)
  unfold gain; fun_prop

/-- A positive definite form controls the norm. -/
theorem norm_le_form (hC : C.PosDef) : ∃ c, 0 ≤ c ∧ ∀ v : Ev r, ‖v‖ ^ 2 ≤ c * ⟪v, act C v⟫ := by
  obtain ⟨q, hq, hqq⟩ := sq_tilt hC.posSemidef
  have hu : IsUnit q.det := by
    have : IsUnit (q * q).det := by rw [hqq]; exact (Matrix.isUnit_iff_isUnit_det _).mp hC.isUnit
    rw [det_mul] at this; exact isUnit_of_mul_isUnit_left this
  refine ⟨‖act q⁻¹‖ ^ 2, by positivity, fun v => ?_⟩
  have e1 : v = act q⁻¹ (act q v) := by rw [← act_mul, nonsing_inv_mul _ hu, act, map_one]; rfl
  have e2 : ⟪v, act C v⟫ = ‖act q v‖ ^ 2 := by rw [← hqq, act_mul, ← act_symm hq, real_inner_self_eq_norm_sq]
  rw [e2, ← mul_pow]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  conv_lhs => rw [e1]
  exact (act q⁻¹).le_opNorm _

/-- **A measurable, bounded, nearly best push.** -/
theorem pick (hC : C.PosDef) (hH : BL L B H) {ε : ℝ} (hε : 0 < ε) : ∃ V : Joint Θ r → Ev r, Measurable V ∧ (∃ R, ∀ w, ‖V w‖ ≤ R) ∧
    ∀ w, push C H w ≤ gain C H w (V w) + ε := by
  classical
  have h1 (w : Joint Θ r) : ∃ i : ℕ, push C H w < gain C H w (denseSeq (Ev r) i) + ε := by
    obtain ⟨v, hv⟩ := exists_lt_of_lt_ciSup (show push C H w - ε < ⨆ v, gain C H w v by
      have : push C H w = ⨆ v, gain C H w v := rfl
      linarith)
    obtain ⟨_, h2, i, rfl⟩ := (denseRange_denseSeq (Ev r)).inter_open_nonempty _ ((gain_cont' (C := C) hH w).isOpen_preimage _ isOpen_Ioi) ⟨v, hv⟩
    exact ⟨i, by have h3 : push C H w - ε < gain C H w (denseSeq (Ev r) i) := h2; linarith⟩
  have hpc : Continuous (push C H) := (push_BL hC.posSemidef hH).lipschitz.continuous
  have h2 (i : ℕ) : MeasurableSet {w : Joint Θ r | push C H w < gain C H w (denseSeq (Ev r) i) + ε} :=
    (isOpen_lt hpc ((gain_cont hH _).add continuous_const)).measurableSet
  let V (w : Joint Θ r) : Ev r := denseSeq (Ev r) (Nat.find (h1 w))
  have hV (w) : push C H w < gain C H w (V w) + ε := Nat.find_spec (h1 w)
  obtain ⟨c, hc, hcv⟩ := norm_le_form hC
  refine ⟨V, (measurable_from_nat (f := denseSeq (Ev r))).comp (measurable_find h1 h2), ⟨√(c * (4 * B + 2 * ε)), fun w => ?_⟩, fun w => (hV w).le⟩
  have a1 := (abs_le.mp ((push_BL hC.posSemidef hH).bdd w)).1
  have a2 := (abs_le.mp (hH.bdd (w + toLp 2 (0, act C (V w))))).2
  have a3 := hV w
  unfold gain at a3
  refine Real.le_sqrt_of_sq_le ((hcv _).trans (mul_le_mul_of_nonneg_left ?_ hc))
  linarith
end Projection.Law
#print axioms Projection.Law.pick
