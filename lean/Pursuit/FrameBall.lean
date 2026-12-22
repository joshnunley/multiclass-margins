import Pursuit.Net
import Pursuit.FrameHaar
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! Under a rotation invariant law on orthonormal frames all balls of the
same radius have equal mass, so each has at least the inverse size of a net. -/
open MeasureTheory Set Metric Matrix WithLp
open scoped ENNReal
noncomputable section
namespace Projection.Law
variable {d r : ℕ}

/-- The entries of a matrix as one Euclidean vector. -/
def vec (U : Matrix (Fin d) (Fin r) ℝ) : EuclideanSpace ℝ (Fin d × Fin r) := toLp 2 fun p => U p.1 p.2

theorem vec_sub (U V : Matrix (Fin d) (Fin r) ℝ) : vec U - vec V = vec (U - V) := rfl

theorem vec_norm_sq (U : Matrix (Fin d) (Fin r) ℝ) : ‖vec U‖ ^ 2 = (Uᵀ * U).trace := by
  rw [EuclideanSpace.real_norm_sq_eq, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [vec, trace, diag_apply, mul_apply, transpose_apply, sq]

theorem vec_frame {U : Matrix (Fin d) (Fin r) ℝ} (h : Uᵀ * U = 1) : ‖vec U‖ = Real.sqrt r := by
  rw [← Real.sqrt_sq (norm_nonneg (vec U)), vec_norm_sq, h, trace_one, Fintype.card_fin]

theorem vec_rotate {R : Matrix (Fin d) (Fin d) ℝ} (hR : Rᵀ * R = 1) (U V : Matrix (Fin d) (Fin r) ℝ) :
    dist (vec (R * U)) (vec (R * V)) = dist (vec U) (vec V) := by
  rw [dist_eq_norm, dist_eq_norm, vec_sub, vec_sub, ← Matrix.mul_sub]
  rw [← Real.sqrt_sq (norm_nonneg (vec (R * (U - V)))), ← Real.sqrt_sq (norm_nonneg (vec (U - V))),
    vec_norm_sq, vec_norm_sq, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul]

/-- The linear isometry of a frame. -/
def inject (U : Matrix (Fin d) (Fin r) ℝ) (h : Uᵀ * U = 1) :
    EuclideanSpace ℝ (Fin r) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toLinearMap := Matrix.toEuclideanLin U
  norm_map' x := by
    obtain ⟨x, rfl⟩ := toLp_surjective 2 x
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    have e (m : ℕ) (z : Fin m → ℝ) : ∑ i, (toLp 2 z : EuclideanSpace ℝ (Fin m)) i ^ 2 = z ⬝ᵥ z := by
      simp [dotProduct, sq]
    have : Matrix.toEuclideanLin U (toLp 2 x) = toLp 2 (U *ᵥ x) := rfl
    rw [this, e, e, dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]

/-- Any frame can be rotated to any other. -/
theorem transitive {U V : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) :
    ∃ R : Matrix (Fin d) (Fin d) ℝ, Rᵀ * R = 1 ∧ R * V = U := by
  let L : LinearMap.range (inject V hV).toLinearMap →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
    (inject U hU).comp (inject V hV).equivRange.symm.toLinearIsometry
  let T := L.extend
  let R : Matrix (Fin d) (Fin d) ℝ := Matrix.toEuclideanLin.symm T.toLinearMap
  have hR : Matrix.toEuclideanLin R = T.toLinearMap := LinearEquiv.apply_symm_apply _ _
  have hRa (x : Fin d → ℝ) : (toLp 2 (R *ᵥ x) : EuclideanSpace ℝ (Fin d)) = T (toLp 2 x) := by
    have := congrArg (fun f => f (toLp 2 x)) hR
    exact this
  refine ⟨R, ?_, ?_⟩
  · ext i j
    have h1 : inner ℝ (T (EuclideanSpace.single i 1)) (T (EuclideanSpace.single j 1)) =
        inner ℝ (EuclideanSpace.single i (1:ℝ)) (EuclideanSpace.single j (1:ℝ)) := T.inner_map_map _ _
    have h2 (i : Fin d) : T (EuclideanSpace.single i 1) = toLp 2 fun k => R k i := by
      have := hRa (Pi.single i 1)
      rw [mulVec_single_one] at this
      exact this.symm
    rw [h2, h2, EuclideanSpace.inner_single_left] at h1
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, one_mul] at h1
    rw [mul_apply]
    simp only [transpose_apply]
    rw [Finset.sum_congr rfl fun k _ => mul_comm (R k i) (R k j), h1]
    simp [Matrix.one_apply]
  · ext i j
    have h1 : T ((inject V hV) (EuclideanSpace.single j 1)) = (inject U hU) (EuclideanSpace.single j 1) := by
      have hs := L.extend_apply ((inject V hV).equivRange (EuclideanSpace.single j 1))
      have hc (y) : L y = (inject U hU) ((inject V hV).equivRange.symm y) := rfl
      rw [hc, LinearIsometryEquiv.symm_apply_apply] at hs
      exact hs
    have h2 (W : Matrix (Fin d) (Fin r) ℝ) (hW : Wᵀ * W = 1) :
        (inject W hW) (EuclideanSpace.single j 1) = toLp 2 fun k => W k j := by
      have : (inject W hW) (toLp 2 (Pi.single j 1)) = toLp 2 (W *ᵥ Pi.single j 1) := rfl
      rw [mulVec_single_one] at this
      exact this
    rw [h2, h2, ← hRa] at h1
    have := congrArg (fun z : EuclideanSpace ℝ (Fin d) => z i) h1
    simpa [mul_apply, mulVec, dotProduct] using this

variable [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

omit [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)] in
theorem vec_continuous : Continuous (vec : Matrix (Fin d) (Fin r) ℝ → _) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => continuous_id.matrix_elem p.1 p.2)

/-- Lower bound for the mass of a ball around a frame. -/
theorem ball_mass {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ]
    (hσ : Rotation.Invariant σ) {U₀ : Matrix (Fin d) (Fin r) ℝ} (h₀ : U₀ᵀ * U₀ = 1) {η : ℝ} (hη : 0 < η) :
    1 ≤ ENNReal.ofReal ((1 + 2 * Real.sqrt r / η) ^ (d * r)) * σ {U | dist (vec U) (vec U₀) ≤ η} := by
  let S : Set (EuclideanSpace ℝ (Fin d × Fin r)) := vec '' {U | Uᵀ * U = 1}
  obtain ⟨N, h1, h2, h3⟩ := exists_net (S := S) (Real.sqrt_nonneg r) hη (by
    rintro _ ⟨U, hU, rfl⟩; exact (vec_frame hU).le)
  have hm (y) : MeasurableSet {U : Matrix (Fin d) (Fin r) ℝ | dist (vec U) y ≤ η} :=
    (isClosed_le (vec_continuous.dist continuous_const) continuous_const).measurableSet
  have hcov : ∀ᵐ U ∂σ, U ∈ ⋃ y ∈ N, {U | dist (vec U) y ≤ η} := by
    filter_upwards [hσ.frame] with U hU
    obtain ⟨y, hy, hd⟩ := h2 _ ⟨U, hU, rfl⟩
    exact mem_iUnion₂.mpr ⟨y, hy, hd⟩
  have hone : σ (⋃ y ∈ N, {U | dist (vec U) y ≤ η}) = 1 :=
    (prob_compl_eq_zero_iff (Finset.measurableSet_biUnion _ fun y _ => hm y)).mp hcov
  have heq (y) (hy : y ∈ N) : σ {U | dist (vec U) y ≤ η} = σ {U | dist (vec U) (vec U₀) ≤ η} := by
    obtain ⟨V, hV, rfl⟩ := h1 y hy
    obtain ⟨R, hR, hRV⟩ := transitive h₀ hV
    have e : {U | dist (vec U) (vec V) ≤ η} = (fun U => R * U) ⁻¹' {U | dist (vec U) (vec U₀) ≤ η} := by
      ext U
      simp only [mem_ofPred_eq, mem_preimage]
      rw [← hRV, vec_rotate hR]
    rw [e, (hσ.left R hR).measure_preimage (hm _).nullMeasurableSet]
  calc 1 = σ (⋃ y ∈ N, {U | dist (vec U) y ≤ η}) := hone.symm
    _ ≤ ∑ y ∈ N, σ {U | dist (vec U) y ≤ η} := measure_biUnion_finset_le _ _
    _ = N.card * σ {U | dist (vec U) (vec U₀) ≤ η} := by
        rw [Finset.sum_congr rfl heq, Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_left ?_ _
        rw [← ENNReal.ofReal_natCast]
        refine ENNReal.ofReal_le_ofReal (h3.trans (le_of_eq ?_))
        rw [finrank_euclideanSpace, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

end Projection.Law
#print axioms Projection.Law.transitive
#print axioms Projection.Law.ball_mass
