import Angle
import Haar
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
/-! Uniform random frames. An invariant probability law on frames is unique, so it is the law of the
Gram-Schmidt frame of independent Gaussian columns, in any fixed flag. This bounds the chance that
several images of fixed vectors are close to prescribed vectors at the same time. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {d r : ℕ}

/-- A matrix as a map between score directions and rows. -/
def app (U : Matrix (Fin d) (Fin r) ℝ) (e : Ev r) : Ev d := toLp 2 (U *ᵥ ofLp e)

theorem app_add (U : Matrix (Fin d) (Fin r) ℝ) (x y : Ev r) : app U (x + y) = app U x + app U y := by
  simp only [app, ofLp_add, mulVec_add, toLp_add]

theorem app_smul (U : Matrix (Fin d) (Fin r) ℝ) (c : ℝ) (x : Ev r) : app U (c • x) = c • app U x := by
  simp only [app, ofLp_smul, mulVec_smul, toLp_smul]

theorem app_sub (U : Matrix (Fin d) (Fin r) ℝ) (x y : Ev r) : app U (x - y) = app U x - app U y := by
  rw [sub_eq_add_neg, sub_eq_add_neg, app_add, ← neg_one_smul ℝ y, app_smul, neg_one_smul]

theorem app_mul {m : ℕ} (R : Matrix (Fin m) (Fin d) ℝ) (U : Matrix (Fin d) (Fin r) ℝ) (e : Ev r) : app (R * U) e = app R (app U e) := by
  simp only [app, mulVec_mulVec]

theorem inner_app (U : Matrix (Fin d) (Fin r) ℝ) (e : Ev r) (x : Ev d) : ⟪app U e, x⟫ = ⟪e, app Uᵀ x⟫ := by
  simp only [app, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [dotProduct_mulVec, mulVec_transpose]

theorem app_one (e : Ev r) : app 1 e = e := by simp [app]

theorem app_inner {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (x y : Ev r) : ⟪app U x, app U y⟫ = ⟪x, y⟫ := by
  rw [inner_app]
  have : app Uᵀ (app U y) = y := by simp only [app, mulVec_mulVec, hU, one_mulVec]
  rw [this]

theorem app_norm {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (x : Ev r) : ‖app U x‖ = ‖x‖ := by
  have h := app_inner hU x x
  rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at h
  exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h

theorem app_cont : Continuous fun p : Matrix (Fin d) (Fin r) ℝ × Ev r => app p.1 p.2 := by
  unfold app
  exact (PiLp.continuous_toLp 2 _).comp (continuous_fst.matrix_mulVec ((PiLp.continuous_ofLp 2 _).comp continuous_snd))

/-- The first columns of the identity. -/
def lead (d r : ℕ) : Matrix (Fin d) (Fin r) ℝ := Matrix.of fun i j => if (i:ℕ) = j then 1 else 0

/-- Every frame is part of an orthogonal matrix. -/
theorem complete {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) : ∃ B : Matrix (Fin d) (Fin d) ℝ, Bᵀ * B = 1 ∧ B * lead d r = U := by
  have hn (j) : ‖(toLp 2 (U.col j) : Ev d)‖ = 1 := by
    have := app_norm hU (EuclideanSpace.single j 1)
    rw [PiLp.norm_single, norm_one] at this
    rw [← this, app]; congr 2; simp
  have ho : Orthonormal ℝ fun j : Fin r => (toLp 2 (U.col j) : Ev d) := by
    refine ⟨hn, fun i j hij => ?_⟩
    have := congrFun (congrFun hU i) j
    rw [Matrix.one_apply_ne hij, Matrix.mul_apply] at this
    show ⟪(toLp 2 (U.col i) : Ev d), toLp 2 (U.col j)⟫ = 0
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
    exact this
  have hr : r ≤ d := by
    have := ho.linearIndependent.fintype_card_le_finrank
    simpa using this
  let v : Fin d → Ev d := fun i => if h : (i:ℕ) < r then toLp 2 (U.col ⟨i, h⟩) else 0
  let s : Set (Fin d) := {i | (i:ℕ) < r}
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    have h := ho.comp (fun i : s => (⟨i.1, i.2⟩ : Fin r)) fun a b hab => Subtype.ext (Fin.ext (by simpa using hab))
    refine cast (congrArg (Orthonormal ℝ) (funext fun i => ?_)) h
    have hi : ((i:Fin d):ℕ) < r := i.2
    simp [v, hi]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨Matrix.of fun k i => b i k, ?_, ?_⟩
  · ext i j
    have h := orthonormal_iff_ite.mp b.orthonormal j i
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
    rw [Matrix.mul_apply, Matrix.one_apply]
    calc _ = ofLp (b i) ⬝ᵥ ofLp (b j) := rfl
      _ = _ := by rw [h]; simp [eq_comm]
  · ext k j
    rw [Matrix.mul_apply, Finset.sum_eq_single (Fin.castLE hr j)]
    · have h := hb (Fin.castLE hr j) (show ((Fin.castLE hr j : Fin d) : ℕ) < r from j.2)
      simp only [Matrix.of_apply, lead, Fin.val_castLE, if_true, mul_one, h, v]
      simp
    · intro i _ hi
      have : (i:ℕ) ≠ j := fun e => hi (Fin.ext e)
      simp [lead, this]
    · simp

section Unique
variable [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

/-- **The invariant probability law on frames is unique.** -/
theorem uniform_unique {σ σ' : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ] [IsProbabilityMeasure σ']
    (h : Projection.Rotation.Invariant σ) (h' : Projection.Rotation.Invariant σ') {φ : Matrix (Fin d) (Fin r) ℝ → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ U, φ U ∂σ = ∫⁻ U, φ U ∂σ' := by
  let G := unitary (Matrix (Fin d) (Fin d) ℝ)
  let _ : MeasurableSpace (Matrix (Fin d) (Fin d) ℝ) := borel _
  have : BorelSpace (Matrix (Fin d) (Fin d) ℝ) := ⟨rfl⟩
  have : SecondCountableTopology (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (SecondCountableTopology (Fin d → Fin r → ℝ))
  have : CompactSpace G := isCompact_iff_compactSpace.mp (unitary_compact d)
  let ν : Measure G := Measure.haarMeasure ⊤
  have hν : IsProbabilityMeasure ν := ⟨Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))⟩
  have ho (O : G) : (O : Matrix (Fin d) (Fin d) ℝ)ᵀ * O = 1 := by
    have := (Unitary.mem_iff.mp O.2).1
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  let I (U : Matrix (Fin d) (Fin r) ℝ) : ℝ≥0∞ := ∫⁻ O : G, φ (((O⁻¹ : G) : Matrix (Fin d) (Fin d) ℝ) * U) ∂ν
  have hc : Continuous fun p : G × Matrix (Fin d) (Fin r) ℝ => ((p.1⁻¹ : G) : Matrix (Fin d) (Fin d) ℝ) * p.2 :=
    (continuous_subtype_val.comp (continuous_inv.comp continuous_fst)).matrix_mul continuous_snd
  have hI {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) : I U = I (lead d r) := by
    obtain ⟨B, hB, rfl⟩ := complete hU
    let g : G := ⟨B, Unitary.mem_iff.mpr (by
      rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      exact ⟨hB, mul_eq_one_comm.mp hB⟩)⟩
    have e := lintegral_mul_left_eq_self (μ := ν) (fun O : G => φ (((O⁻¹ : G) : Matrix (Fin d) (Fin d) ℝ) * lead d r)) g⁻¹
    rw [show I (lead d r) = _ from e.symm]
    refine lintegral_congr fun O => congrArg φ ?_
    rw [_root_.mul_inv_rev, inv_inv]
    exact (Matrix.mul_assoc _ _ _).symm
  have key {τ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure τ] (hτ : Projection.Rotation.Invariant τ) : ∫⁻ U, φ U ∂τ = I (lead d r) := by
    have h1 (O : G) : ∫⁻ U, φ (((O⁻¹ : G) : Matrix (Fin d) (Fin d) ℝ) * U) ∂τ = ∫⁻ U, φ U ∂τ :=
      (hτ.left _ (ho O⁻¹)).lintegral_comp hφ
    calc ∫⁻ U, φ U ∂τ = ∫⁻ O : G, ∫⁻ U, φ (((O⁻¹ : G) : Matrix (Fin d) (Fin d) ℝ) * U) ∂τ ∂ν := by
          simp_rw [h1]; rw [lintegral_const, measure_univ, mul_one]
      _ = ∫⁻ U, I U ∂τ := lintegral_lintegral_swap (hφ.comp hc.measurable).aemeasurable
      _ = ∫⁻ _, I (lead d r) ∂τ := lintegral_congr_ae (hτ.frame.mono fun U hU => hI hU)
      _ = _ := by rw [lintegral_const, measure_univ, mul_one]
  rw [key h, key h']
end Unique

/-- **A product of terms that each see one new variable** has a mean at most the product of the bounds. -/
theorem chain_le {E : Type*} [MeasurableSpace E] {γ : Measure E} [IsProbabilityMeasure γ] : ∀ {m : ℕ} (T : Fin m → (Fin m → E) → ℝ≥0∞) (C : Fin m → ℝ≥0∞),
    (∀ j G G', (∀ i ≤ j, G i = G' i) → T j G = T j G') → (∀ j G, Measurable fun x => T j (Function.update G j x)) →
    (∀ j G, ∫⁻ x, T j (Function.update G j x) ∂γ ≤ C j) → (∀ j, C j ≠ ⊤) → ∫⁻ G, ∏ j, T j G ∂(Measure.pi fun _ => γ) ≤ ∏ j, C j
  | 0, T, C, _, _, _, _ => by simp
  | m + 1, T, C, h1, h2, h3, h4 => by
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => γ) 0).symm
    rw [← hp.lintegral_comp_emb (MeasurableEquiv.measurableEmbedding _)]
    refine (lintegral_prod_le _).trans ?_
    simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_zero, Fin.prod_univ_succ]
    rcases isEmpty_or_nonempty E with hE | ⟨⟨e₀⟩⟩
    · exact absurd (measure_univ (μ := γ)) (by rw [univ_eq_empty_iff.mpr hE, measure_empty]; exact zero_ne_one)
    let G₀ : Fin (m + 1) → E := fun _ => e₀
    have a1 (x : E) (G : Fin m → E) : T 0 (Fin.cons x G) = T 0 (Function.update G₀ 0 x) := h1 0 _ _ fun i hi => by
      rw [Fin.le_zero_iff.mp hi, Function.update_self]; rfl
    have a2 : ∀ᵐ x ∂γ, T 0 (Function.update G₀ 0 x) < ⊤ := ae_lt_top (h2 0 G₀) (ne_top_of_le_ne_top (h4 0) (h3 0 G₀))
    have a3 (x : E) : ∫⁻ G, ∏ j : Fin m, T j.succ (Fin.cons x G) ∂(Measure.pi fun _ : Fin m => γ) ≤ ∏ j : Fin m, C j.succ := by
      refine chain_le (fun j G => T j.succ (Fin.cons x G)) (fun j => C j.succ) (fun j G G' h => ?_) (fun j G => ?_) (fun j G => ?_) fun j => h4 _
      · refine h1 _ _ _ fun i hi => ?_
        rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨k, rfl⟩
        · rfl
        · exact h k (Fin.succ_le_succ_iff.mp hi)
      · simp only [Fin.cons_update]; exact h2 _ _
      · simp only [Fin.cons_update]; exact h3 _ _
    have a4 : ∏ j : Fin m, C j.succ ≠ ⊤ := ENNReal.prod_ne_top fun j _ => h4 _
    calc _ ≤ ∫⁻ x, T 0 (Function.update G₀ 0 x) * ∏ j : Fin m, C j.succ ∂γ := by
          refine lintegral_mono_ae (a2.mono fun x hx => ?_)
          have e : (fun G : Fin m → E => T 0 (Fin.cons x G) * ∏ j : Fin m, T j.succ (Fin.cons x G)) =
              fun G => T 0 (Function.update G₀ 0 x) * ∏ j : Fin m, T j.succ (Fin.cons x G) := funext fun G => by rw [a1]
          refine (le_of_eq (congrArg (fun F => ∫⁻ G, F G ∂(Measure.pi fun _ : Fin m => γ)) e)).trans ?_
          rw [lintegral_const_mul' _ _ hx.ne]
          exact mul_le_mul_right (a3 x) _
      _ = (∫⁻ x, T 0 (Function.update G₀ 0 x) ∂γ) * ∏ j : Fin m, C j.succ := lintegral_mul_const' _ _ a4
      _ ≤ _ := mul_le_mul_left (h3 0 G₀) _
end Multi
#print axioms Multi.uniform_unique
#print axioms Multi.chain_le
