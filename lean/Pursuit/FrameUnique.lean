import Pursuit.FrameBall
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
/-! **There is one rotation invariant law on frames.** Two such laws give the same mass to all balls
of a given radius. So the means of a continuous function under the two laws are close. -/
open MeasureTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Rotation
/-- Two laws with a common symmetric kernel of constant mass give close means. -/
theorem close_means {Ω : Type*} [MeasurableSpace Ω] {σ τ : Measure Ω} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] {S : Set Ω} (hσ : ∀ᵐ U ∂σ, U ∈ S) (hτ : ∀ᵐ U ∂τ, U ∈ S)
    {k : Ω → Ω → ℝ} (mk : Measurable (Function.uncurry k)) (k0 : ∀ U V, 0 ≤ k U V) (k1 : ∀ U V, k U V ≤ 1) (ks : ∀ U V, k U V = k V U) {a b : ℝ}
    (ha : ∀ U ∈ S, ∫ V, k U V ∂σ = a) (hb : ∀ U ∈ S, ∫ V, k U V ∂τ = b) (b0 : 0 < b) {f : Ω → ℝ} (mf : Measurable f) {B : ℝ} (hB : ∀ U, |f U| ≤ B) {ε : ℝ}
    (hf : ∀ U ∈ S, ∀ V ∈ S, k U V ≠ 0 → |f U - f V| ≤ ε) : |∫ U, f U ∂σ - ∫ U, f U ∂τ| ≤ ε := by
  have IK : Integrable (fun p : Ω × Ω => k p.1 p.2 * f p.1) (τ.prod σ) := by
    refine Integrable.of_bound (mk.mul (mf.comp measurable_fst)).aestronglyMeasurable B (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (k0 _ _)]
    exact (mul_le_mul (k1 _ _) (hB _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have Ik : Integrable (fun p : Ω × Ω => k p.1 p.2) (τ.prod σ) :=
    Integrable.of_bound mk.aestronglyMeasurable 1 (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (k0 _ _)]; exact k1 _ _)
  have cc : a = b := by
    have x : ∫ p, k p.1 p.2 ∂τ.prod σ = a := by
      rw [integral_prod _ Ik, integral_congr_ae (hτ.mono fun U hU => ha U hU)]; simp
    have y : ∫ p, k p.1 p.2 ∂τ.prod σ = b := by
      rw [integral_prod_symm _ Ik]
      have h : ∀ᵐ V ∂σ, ∫ U, k U V ∂τ = b := hσ.mono fun V hV => by simp only [ks _ V]; exact hb V hV
      rw [integral_congr_ae h]; simp
    rw [← x, y]
  have x : ∫ p, k p.1 p.2 * f p.1 ∂τ.prod σ = a * ∫ U, f U ∂τ := by
    rw [integral_prod _ IK, ← integral_const_mul]
    refine integral_congr_ae (hτ.mono fun U hU => ?_)
    change ∫ V, k U V * f U ∂σ = _
    rw [integral_mul_const, ha U hU]
  have If : Integrable f σ := Integrable.of_bound mf.aestronglyMeasurable B (Eventually.of_forall hB)
  have y : |∫ p, k p.1 p.2 * f p.1 ∂τ.prod σ - b * ∫ V, f V ∂σ| ≤ b * ε := by
    rw [integral_prod_symm _ IK, ← integral_const_mul, ← integral_sub (IK.integral_prod_right) (If.const_mul _)]
    have h : ∀ᵐ V ∂σ, ‖∫ U, k U V * f U ∂τ - b * f V‖ ≤ b * ε := by
      filter_upwards [hσ] with V hV
      have e1 : ∫ U, k U V ∂τ = b := by simp only [ks _ V]; exact hb V hV
      have mV : Measurable fun U => k U V := mk.comp (measurable_id.prodMk measurable_const)
      have i1 : Integrable (fun U => k U V * f U) τ := by
        refine Integrable.of_bound (mV.mul mf).aestronglyMeasurable B (Eventually.of_forall fun U => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (k0 _ _)]
        exact (mul_le_mul (k1 _ _) (hB _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
      have i2 : Integrable (fun U => k U V) τ := Integrable.of_bound mV.aestronglyMeasurable 1 (Eventually.of_forall fun p => by rw [Real.norm_eq_abs, abs_of_nonneg (k0 _ _)]; exact k1 _ _)
      rw [← e1, ← integral_mul_const, ← integral_sub i1 (i2.mul_const _), ← integral_mul_const]
      refine norm_integral_le_of_norm_le (i2.mul_const _) (hτ.mono fun U hU => ?_)
      rw [← mul_sub, norm_mul, Real.norm_of_nonneg (k0 _ _)]
      by_cases q : k U V = 0
      · simp only [q, zero_mul, le_refl]
      · exact mul_le_mul_of_nonneg_left (hf U hU V hV q) (k0 _ _)
    have := norm_integral_le_of_norm_le_const h
    rwa [probReal_univ, mul_one] at this
  rw [x, cc, ← mul_sub, abs_mul, abs_of_pos b0] at y
  rw [abs_sub_comm]
  exact le_of_mul_le_mul_left y b0

variable {d : ℕ} {r : Type} [Fintype r] [DecidableEq r]

/-- Any frame can be rotated to any other. -/
theorem transitive {U V : Matrix (Fin d) r ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) : ∃ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ * R = 1 ∧ R * V = U := by
  let e := Fintype.equivFin r
  have f {W : Matrix (Fin d) r ℝ} (h : Wᵀ * W = 1) : (W.submatrix id e.symm)ᵀ * W.submatrix id e.symm = 1 := by
    ext i j
    have := congrFun (congrFun h (e.symm i)) (e.symm j)
    simpa [mul_apply, one_apply] using this
  obtain ⟨R, h1, h2⟩ := Projection.Law.transitive (f hU) (f hV)
  refine ⟨R, h1, ?_⟩
  ext i j
  have := congrFun (congrFun h2 i) (e j)
  simpa [mul_apply, submatrix_apply] using this

theorem norm_turn {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) (W : Matrix (Fin d) r ℝ) : ‖R * W‖ = ‖W‖ := by
  have n (A : Matrix (Fin d) r ℝ) : ‖A‖ * ‖A‖ = ‖Aᵀ * A‖ := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self A
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.symm
  have e : (R * W)ᵀ * (R * W) = Wᵀ * W := by rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul]
  have a := n (R * W)
  rw [e, ← n W] at a
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp a

variable [MeasurableSpace (Matrix (Fin d) r ℝ)] [BorelSpace (Matrix (Fin d) r ℝ)]

theorem frames_compact : IsCompact {U : Matrix (Fin d) r ℝ | Uᵀ * U = 1} := by
  have hs : IsCompact (univ.pi fun _ => univ.pi fun _ => Icc (-1:ℝ) 1 : Set (Fin d → r → ℝ)) := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hs' : IsCompact {U : Matrix (Fin d) r ℝ | ∀ i j, U i j ∈ Icc (-1:ℝ) 1} := by
    refine (congrArg IsCompact ?_).mp hs
    exact Set.ext fun y => ⟨fun h i j => h i trivial j trivial, fun h i _ j _ => h i j⟩
  refine hs'.of_isClosed_subset (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const) fun U hU i j => frame_bound hU i j

theorem ball_same {σ : Measure (Matrix (Fin d) r ℝ)} (h : Invariant σ) {U V : Matrix (Fin d) r ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (δ : ℝ) :
    σ {W | ‖U - W‖ ≤ δ} = σ {W | ‖V - W‖ ≤ δ} := by
  obtain ⟨R, hR, e⟩ := transitive hU hV
  have m : MeasurableSet {W : Matrix (Fin d) r ℝ | ‖U - W‖ ≤ δ} := (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  rw [← (h.left R hR).measure_preimage m.nullMeasurableSet]
  congr 1
  ext W
  simp only [mem_preimage, mem_ofPred_eq]
  rw [← e, ← Matrix.mul_sub, norm_turn hR]

/-- The kernel of a ball. -/
def ball (δ : ℝ) (U V : Matrix (Fin d) r ℝ) : ℝ := {W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ}.indicator (fun _ => 1) (U - V)

theorem shell_meas (δ : ℝ) : MeasurableSet {W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ} := (isClosed_le continuous_norm continuous_const).measurableSet

theorem ball_symm (δ : ℝ) (U V : Matrix (Fin d) r ℝ) : ball δ U V = ball δ V U := by
  have : (U - V) ∈ {W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ} ↔ (V - U) ∈ {W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ} := by change ‖U - V‖ ≤ δ ↔ ‖V - U‖ ≤ δ; rw [norm_sub_rev]
  by_cases h : (U - V) ∈ {W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ}
  · rw [ball, ball, indicator_of_mem h, indicator_of_mem (this.mp h)]
  · rw [ball, ball, indicator_of_notMem h, indicator_of_notMem fun a => h (this.mpr a)]

theorem ball_int {ρ : Measure (Matrix (Fin d) r ℝ)} (δ : ℝ) (U : Matrix (Fin d) r ℝ) : ∫ V, ball δ U V ∂ρ = ρ.real {W | ‖U - W‖ ≤ δ} := by
  have m : MeasurableSet {W : Matrix (Fin d) r ℝ | ‖U - W‖ ≤ δ} := (isClosed_le (continuous_const.sub continuous_id).norm continuous_const).measurableSet
  have e : (fun V => ball δ U V) = {W | ‖U - W‖ ≤ δ}.indicator fun _ => (1:ℝ) := rfl
  rw [e, integral_indicator_const _ m, smul_eq_mul, mul_one]

theorem ball_meas [SecondCountableTopology (Matrix (Fin d) r ℝ)] (δ : ℝ) : Measurable (Function.uncurry (ball (d := d) (r := r) δ)) := by
  have c : Measurable fun p : Matrix (Fin d) r ℝ × Matrix (Fin d) r ℝ => p.1 - p.2 := (continuous_fst.sub continuous_snd).measurable
  have i : Measurable ({W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ}.indicator fun _ => (1:ℝ)) := measurable_const.indicator (shell_meas δ)
  exact i.comp c

theorem ball_pos {τ : Measure (Matrix (Fin d) r ℝ)} [SecondCountableTopology (Matrix (Fin d) r ℝ)] [IsProbabilityMeasure τ] (hτ : Invariant τ) {U₀ : Matrix (Fin d) r ℝ} (hU₀ : U₀ᵀ * U₀ = 1) {δ : ℝ} (δ0 : 0 < δ) :
    0 < τ.real {W | ‖U₀ - W‖ ≤ δ} := by
  have n : τ {U | Uᵀ * U = 1} ≠ 0 := by
    rw [(prob_compl_eq_zero_iff (frames_compact.isClosed.measurableSet)).mp hτ.frame]; exact one_ne_zero
  obtain ⟨U, hU, p⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure n
  have c : Continuous fun W : Matrix (Fin d) r ℝ => ‖U - W‖ := (continuous_const.sub continuous_id).norm
  have o : {W : Matrix (Fin d) r ℝ | ‖U - W‖ < δ} ∈ 𝓝 U := (isOpen_lt c continuous_const).mem_nhds (by simpa using δ0)
  have q := p {W | ‖U - W‖ ≤ δ} (mem_nhdsWithin_of_mem_nhds (mem_of_superset o fun W (hW : ‖U - W‖ < δ) => (show ‖U - W‖ ≤ δ from hW.le)))
  rw [ball_same hτ hU hU₀] at q
  exact ENNReal.toReal_pos q.ne' (measure_ne_top _ _)

theorem near_ball {δ : ℝ} {U V : Matrix (Fin d) r ℝ} (h : ball δ U V ≠ 0) : ‖U - V‖ ≤ δ := by
  by_contra q
  have n : U - V ∉ {W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ} := q
  exact h (indicator_of_notMem n _)

theorem frame_modulus {f : Matrix (Fin d) r ℝ → ℝ} (hf : Continuous f) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ U V : Matrix (Fin d) r ℝ, Uᵀ * U = 1 → Vᵀ * V = 1 → ‖U - V‖ ≤ δ → |f U - f V| ≤ ε := by
  have u := frames_compact (d := d) (r := r).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ, δ0, hδ⟩ := Metric.uniformContinuousOn_iff_le.mp u ε hε
  refine ⟨δ, δ0, fun U V hU hV h => ?_⟩
  have := hδ U hU V hV (by rw [dist_eq_norm]; exact h)
  rwa [Real.dist_eq] at this

theorem mean_near [SecondCountableTopology (Matrix (Fin d) r ℝ)] {σ τ : Measure (Matrix (Fin d) r ℝ)} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hσ : Invariant σ) (hτ : Invariant τ)
    {f : Matrix (Fin d) r ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ U, |f U| ≤ B) {ε : ℝ} (hε : 0 < ε) : |∫ U, f U ∂σ - ∫ U, f U ∂τ| ≤ ε := by
  obtain ⟨U₀, hU₀⟩ := hσ.frame.exists
  obtain ⟨δ, δ0, hδ⟩ := frame_modulus hf hε
  have sec {ρ : Measure (Matrix (Fin d) r ℝ)} (hρ : Invariant ρ) (U : Matrix (Fin d) r ℝ) (hU : U ∈ {U : Matrix (Fin d) r ℝ | Uᵀ * U = 1}) :
      ∫ V, ball δ U V ∂ρ = ρ.real {W | ‖U₀ - W‖ ≤ δ} := by
    rw [ball_int]; exact congrArg ENNReal.toReal (ball_same hρ hU hU₀ δ)
  have b0 (U V : Matrix (Fin d) r ℝ) : 0 ≤ ball δ U V := indicator_nonneg (fun _ _ => zero_le_one) _
  have b1 (U V : Matrix (Fin d) r ℝ) : ball δ U V ≤ 1 := indicator_le_self' (s := {W : Matrix (Fin d) r ℝ | ‖W‖ ≤ δ}) (f := fun _ => (1:ℝ)) (fun _ _ => zero_le_one) _
  exact close_means hσ.frame hτ.frame (ball_meas δ) b0 b1 (ball_symm δ) (sec hσ) (sec hτ) (ball_pos hτ hU₀ δ0) hf.measurable hB fun U hU V hV h => hδ U V hU hV (near_ball h)

theorem same_mean [SecondCountableTopology (Matrix (Fin d) r ℝ)] {σ τ : Measure (Matrix (Fin d) r ℝ)} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hσ : Invariant σ) (hτ : Invariant τ)
    {f : Matrix (Fin d) r ℝ → ℝ} (hf : Continuous f) {B : ℝ} (hB : ∀ U, |f U| ≤ B) : ∫ U, f U ∂σ = ∫ U, f U ∂τ := by
  generalize h1 : ∫ U, f U ∂σ = x
  generalize h2 : ∫ U, f U ∂τ = y
  have h (ε : ℝ) (hε : 0 < ε) : |x - y| ≤ ε := by rw [← h1, ← h2]; exact mean_near hσ hτ hf hB hε
  exact sub_eq_zero.mp (abs_nonpos_iff.mp (le_of_forall_pos_le_add fun ε hε => (h ε hε).trans (zero_add ε).ge))

/-- **The invariant law is unique.** -/
theorem unique [SecondCountableTopology (Matrix (Fin d) r ℝ)] {σ τ : Measure (Matrix (Fin d) r ℝ)} [IsProbabilityMeasure σ] [IsProbabilityMeasure τ] (hσ : Invariant σ) (hτ : Invariant τ) : σ = τ :=
  ext_of_forall_integral_eq_of_IsFiniteMeasure fun f => same_mean hσ hτ f.continuous f.norm_coe_le_norm
end Projection.Rotation
#print axioms Projection.Rotation.unique
