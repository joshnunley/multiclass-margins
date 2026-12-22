import Pursuit.FrameField
import Mathlib.Probability.Moments.Variance
import Mathlib.Probability.ProductMeasure
/-! **The Gram matrix of a Gaussian array is near a multiple of the identity** with probability
tending to one. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r]

/-- The rows of a Gaussian array are independent. -/
theorem rows_law (n : Type) [Fintype n] : MeasurePreserving (fun y : n × r → ℝ => fun (a : n) (γ : r) => y (a, γ)) (gauss (n × r)) (Measure.pi fun _ : n => gauss r) := by
  have m : Measurable fun y : n × r → ℝ => fun (a : n) (γ : r) => y (a, γ) := measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun γ => measurable_pi_apply (a, γ)
  refine ⟨m, ?_⟩
  have h := Measure.infinitePi_map_curry (ι := n) (κ := r) (X := ℝ) (fun _ _ => gaussianReal 0 1)
  simp only [Measure.infinitePi_eq_pi] at h
  exact h

theorem coord_memLp (γ : r) (p : ℝ≥0∞) (hp : p ≠ ∞) : MemLp (fun x : r → ℝ => x γ) p (gauss r) := by
  have a := memLp_id_gaussianReal' (μ := 0) (v := 1) p hp
  have b : MeasurePreserving (fun x : r → ℝ => x γ) (gauss r) (gaussianReal 0 1) := measurePreserving_eval (fun _ : r => gaussianReal 0 1) γ
  exact a.comp_measurePreserving b

/-- The product of two coordinates. -/
theorem prod_memLp (α β : r) : MemLp (fun x : r → ℝ => x α * x β - (1 : Mat r) α β) 2 (gauss r) := by
  have a := coord_memLp α 4 (by norm_num)
  have b := coord_memLp β 4 (by norm_num)
  have : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num), ENNReal.toReal_add (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_inv, ENNReal.toReal_ofNat]; norm_num⟩
  exact (b.mul a).sub (memLp_const _)

theorem prod_mean (α β : r) : ∫ x, (x α * x β - (1 : Mat r) α β) ∂gauss r = 0 := by
  have i : Integrable (fun x : r → ℝ => x α * x β) (gauss r) := by
    have := ((prod_memLp α β).integrable one_le_two).add (integrable_const ((1 : Mat r) α β))
    refine this.congr (Eventually.of_forall fun x => ?_)
    simp
  rw [integral_sub i (integrable_const _), integral_const, probReal_univ, one_smul]
  have e : ∫ x : r → ℝ, x α * x β ∂gauss r = (1 : Mat r) α β := by
    by_cases h : α = β
    · subst h
      have b : MeasurePreserving (fun x : r → ℝ => x α) (gauss r) (gaussianReal 0 1) := measurePreserving_eval (fun _ : r => gaussianReal 0 1) α
      have c : ∫ x : r → ℝ, x α * x α ∂gauss r = ∫ t, t * t ∂gaussianReal 0 1 := by
        rw [← b.map_eq, integral_map b.measurable.aemeasurable (by fun_prop)]
      have d := variance_id_gaussianReal (μ := 0) (v := 1)
      rw [variance_eq_integral measurable_id.aemeasurable] at d
      simp only [id_eq, integral_id_gaussianReal, sub_zero, sq, NNReal.coe_one] at d
      rw [c, d, one_apply_eq]
    · have f : (fun x : r → ℝ => x α * x β) = fun x => ∏ γ, (if γ = α then fun t : ℝ => t else if γ = β then fun t => t else fun _ => 1) (x γ) := by
        funext x
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ α), ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ β⟩), Finset.prod_eq_one]
        · simp [Ne.symm h]
        · intro γ hγ
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hγ
          simp [hγ.1, hγ.2]
      rw [f, show gauss r = Measure.pi fun _ => gaussianReal 0 1 from rfl, integral_fintype_prod_eq_prod (𝕜 := ℝ) (fun γ => if γ = α then fun t : ℝ => t else if γ = β then fun t => t else fun _ => 1), one_apply_ne h]
      refine Finset.prod_eq_zero (Finset.mem_univ α) ?_
      simp only [if_true]
      exact integral_id_gaussianReal
  rw [e, sub_self]

/-- One entry of the Gram matrix. -/
theorem entry_tail (α β : r) {c : ℝ} (hc : 0 < c) {N : ℕ} (hN : 0 < N) :
    (gauss (Fin N × r)).real {G | c ≤ |(((N:ℝ)⁻¹ • gram G - 1 : Mat r)) α β|} ≤ Var[fun x : r → ℝ => x α * x β - (1 : Mat r) α β; gauss r] / (N * c ^ 2) := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  set X : (r → ℝ) → ℝ := fun x => x α * x β - (1 : Mat r) α β with hX
  let S : (Fin N → r → ℝ) → ℝ := ∑ i, fun ω => X (ω i)
  have eS (ω : Fin N → r → ℝ) : S ω = ∑ i, X (ω i) := Finset.sum_apply ω _ _
  have L (i : Fin N) : MemLp (fun ω : Fin N → r → ℝ => X (ω i)) 2 (Measure.pi fun _ => gauss r) := (prod_memLp α β).comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => gauss r) i)
  have LS : MemLp S 2 (Measure.pi fun _ : Fin N => gauss r) := memLp_finsetSum' _ fun i _ => L i
  have mean : ∫ ω, S ω ∂Measure.pi (fun _ : Fin N => gauss r) = 0 := by
    simp only [eS]
    rw [integral_finsetSum _ fun i _ => (L i).integrable one_le_two]
    refine Finset.sum_eq_zero fun i _ => ?_
    have b : MeasurePreserving (fun ω : Fin N → r → ℝ => ω i) (Measure.pi fun _ => gauss r) (gauss r) := measurePreserving_eval (fun _ : Fin N => gauss r) i
    have : ∫ ω : Fin N → r → ℝ, X (ω i) ∂Measure.pi (fun _ => gauss r) = ∫ x, X x ∂gauss r := by
      have mX : AEStronglyMeasurable X ((Measure.pi fun _ : Fin N => gauss r).map fun ω : Fin N → r → ℝ => ω i) := by rw [b.map_eq]; exact (prod_memLp α β).aestronglyMeasurable
      conv_rhs => rw [← b.map_eq]
      rw [integral_map b.measurable.aemeasurable mX]
    rw [this]; exact prod_mean α β
  have var : Var[S; Measure.pi fun _ : Fin N => gauss r] = N * Var[X; gauss r] := by
    have := variance_sum_pi (μ := fun _ : Fin N => gauss r) (X := fun _ => X) fun _ => prod_memLp α β
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact this
  have ch := meas_ge_le_variance_div_sq LS (c := N * c) (mul_pos N0 hc)
  rw [mean, var] at ch
  simp only [sub_zero] at ch
  have rl := rows_law (r := r) (Fin N)
  have pre : {G : Fin N × r → ℝ | c ≤ |(((N:ℝ)⁻¹ • gram G - 1 : Mat r)) α β|} = (fun y : Fin N × r → ℝ => fun (a : Fin N) (γ : r) => y (a, γ)) ⁻¹' {ω | N * c ≤ |S ω|} := by
    ext G
    simp only [mem_preimage, mem_ofPred_eq, eS, hX]
    have e : (((N:ℝ)⁻¹ • gram G - 1 : Mat r)) α β = (N:ℝ)⁻¹ * ∑ i, (G (i, α) * G (i, β) - (1 : Mat r) α β) := by
      rw [Matrix.sub_apply, Matrix.smul_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub, ← mul_assoc, inv_mul_cancel₀ N0.ne', one_mul, smul_eq_mul]
      rfl
    rw [e, abs_mul, abs_of_pos (inv_pos.mpr N0), inv_mul_eq_div, le_div_iff₀ N0, mul_comm]
  have mS : NullMeasurableSet {ω : Fin N → r → ℝ | N * c ≤ |S ω|} (Measure.pi fun _ : Fin N => gauss r) :=
    nullMeasurableSet_le aemeasurable_const (continuous_abs.measurable.comp_aemeasurable LS.aestronglyMeasurable.aemeasurable)
  rw [pre, measureReal_def, rl.measure_preimage mS]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ch).trans (le_of_eq ?_)
  rw [ENNReal.toReal_ofReal (div_nonneg (mul_nonneg N0.le (variance_nonneg _ _)) (sq_nonneg _))]
  field_simp

/-- **The event has probability tending to one.** -/
theorem tight_lim {δ : ℝ} (δ0 : 0 < δ) : Tendsto (fun N : ℕ => (gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) atTop (𝓝 1) := by
  set m : ℝ := (Fintype.card r : ℝ) with hm
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  set c : ℝ := δ / (m + 1) with hc
  have c0 : 0 < c := by positivity
  set W : ℝ := ∑ α : r, ∑ β : r, Var[fun x : r → ℝ => x α * x β - (1 : Mat r) α β; gauss r] with hW
  have low : ∀ᶠ N : ℕ in atTop, 1 - W / c ^ 2 * (N:ℝ)⁻¹ ≤ (gauss (Fin N × r)).real {G | gram G ∈ tight N δ} := by
    filter_upwards [eventually_gt_atTop 0] with N hN
    have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
    have sub : {G : Fin N × r → ℝ | gram G ∈ tight N δ}ᶜ ⊆ ⋃ α : r, ⋃ β : r, {G | c ≤ |(((N:ℝ)⁻¹ • gram G - 1 : Mat r)) α β|} := by
      intro G hG
      by_contra h
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at h
      refine hG ⟨?_, ?_⟩
      · have := nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self (arr G))
        rwa [conjTranspose_eq_transpose_of_trivial] at this
      · have : (((N:ℝ)⁻¹ • gram G - 1)ᵀ * ((N:ℝ)⁻¹ • gram G - 1)).trace ≤ ∑ _α : r, ∑ _β : r, c ^ 2 := by
          simp only [trace, diag_apply, mul_apply, transpose_apply]
          refine Finset.sum_le_sum fun β _ => Finset.sum_le_sum fun α _ => ?_
          rw [← sq, ← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (h α β).le 2
        refine this.trans ?_
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hm]
        have q : m * c ≤ δ := by
          rw [hc, mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
        calc m * (m * c ^ 2) = (m * c) ^ 2 := by ring
          _ ≤ δ ^ 2 := pow_le_pow_left₀ (by positivity) q 2
    have mA : MeasurableSet {G : Fin N × r → ℝ | gram G ∈ tight N δ} := by
      let _ : MeasurableSpace (Mat r) := borel _
      have : BorelSpace (Mat r) := ⟨rfl⟩
      exact gram_cont.measurable (tight_closed N δ).measurableSet
    have b : (gauss (Fin N × r)).real {G | gram G ∈ tight N δ}ᶜ ≤ W / c ^ 2 * (N:ℝ)⁻¹ := by
      refine (measureReal_mono sub (measure_ne_top _ _)).trans ?_
      refine (measureReal_iUnion_fintype_le _).trans ((Finset.sum_le_sum fun α _ => (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun β _ => entry_tail α β c0 hN)).trans (le_of_eq ?_))
      rw [hW]
      simp only [← Finset.sum_div]
      field_simp
    rw [probReal_compl_eq_one_sub mA] at b
    linarith
  have t : Tendsto (fun N : ℕ => 1 - W / c ^ 2 * (N:ℝ)⁻¹) atTop (𝓝 1) := by
    have := (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (W / c ^ 2)
    rw [mul_zero] at this
    simpa using this.const_sub 1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' t tendsto_const_nhds low (Eventually.of_forall fun N => measureReal_le_one)
end Projection.Gibbs
#print axioms Projection.Gibbs.tight_lim
