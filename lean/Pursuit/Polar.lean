import Pursuit.GaussQuad
import Pursuit.FrameUnique
import Pursuit.PriceCompact
/-! **The polar decomposition of a Gaussian array.** The frame of the array has the rotation
invariant law, also on an event that depends only on the Gram matrix. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Kronecker MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r]

/-- **A measurable square root.** -/
theorem exists_half [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] :
    ∃ g : Mat r → Mat r, Measurable g ∧ ∀ K, 0 ≤ K → 0 ≤ g K ∧ g K * g K = K := by
  let _ : OrderClosedTopology (Mat r) := cone_closed
  have cl : IsClosed {S : Mat r | 0 ≤ S} := isClosed_le continuous_const continuous_id
  have : PolishSpace (Mat r) := inferInstance
  have : StandardBorelSpace {S : Mat r | 0 ≤ S} := cl.measurableSet.standardBorel
  let f : {S : Mat r | 0 ≤ S} → Mat r := fun S => S.1 * S.1
  have cf : Continuous f := continuous_subtype_val.matrix_mul continuous_subtype_val
  have inj : Function.Injective f := fun S T h => Subtype.ext ((CFC.sq_eq_sq_iff S.1 T.1 S.2 T.2).mp (by rw [sq, sq]; exact h))
  have emb : MeasurableEmbedding f := cf.measurable.measurableEmbedding inj
  obtain ⟨g, mg, e⟩ := emb.exists_measurable_extend (g := Subtype.val) measurable_subtype_coe fun _ => ⟨0⟩
  refine ⟨g, mg, fun K hK => ?_⟩
  have h := congrFun e ⟨CFC.sqrt K, CFC.sqrt_nonneg K⟩
  have h' : g (CFC.sqrt K * CFC.sqrt K) = CFC.sqrt K := h
  rw [CFC.sqrt_mul_sqrt_self K hK] at h'
  rw [h']
  exact ⟨CFC.sqrt_nonneg K, CFC.sqrt_mul_sqrt_self K hK⟩

variable {N : ℕ}

/-- The matrix of an array. -/
def arr (G : Fin N × r → ℝ) : Matrix (Fin N) r ℝ := of fun a γ => G (a, γ)

theorem arr_turn (R : Matrix (Fin N) (Fin N) ℝ) (G : Fin N × r → ℝ) : arr ((R ⊗ₖ (1 : Mat r)) *ᵥ G) = R * arr G := by
  ext a γ
  simp only [arr, of_apply, mulVec, dotProduct, kroneckerMap_apply, Fintype.sum_prod_type, mul_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single γ (fun δ _ hd => by rw [one_apply_ne hd.symm]; ring) (by simp)]
  simp

theorem arr_cont : Continuous (arr (N := N) (r := r)) := continuous_matrix fun a γ => continuous_apply (a, γ)

/-- The Gram matrix of an array. -/
def gram (G : Fin N × r → ℝ) : Mat r := (arr G)ᵀ * arr G

theorem gram_cont : Continuous (gram (N := N) (r := r)) := arr_cont.matrix_transpose.matrix_mul arr_cont

theorem gram_turn {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1) (G : Fin N × r → ℝ) : gram ((R ⊗ₖ (1 : Mat r)) *ᵥ G) = gram G := by
  rw [gram, arr_turn, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hR, Matrix.one_mul, gram]

theorem turn_law {R : Matrix (Fin N) (Fin N) ℝ} (hR : Rᵀ * R = 1) : MeasurePreserving (fun G : Fin N × r → ℝ => (R ⊗ₖ (1 : Mat r)) *ᵥ G) (gauss (Fin N × r)) (gauss (Fin N × r)) := by
  refine gauss_turn ?_
  rw [← kroneckerMap_transpose, transpose_one, ← mul_kronecker_mul, hR, Matrix.one_mul, one_kronecker_one]

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] [SecondCountableTopology (Matrix (Fin N) r ℝ)]
  [MeasurableSpace (Mat r)] [BorelSpace (Mat r)]

/-- **The law of the frame of a Gaussian array.** -/
theorem polar {E : Set (Mat r)} (mE : MeasurableSet E) {v : Mat r → Mat r} (cv : Measurable fun G : Fin N × r → ℝ => arr G * v (gram G)) (hv : ∀ K ∈ E, (v K)ᵀ * K * v K = 1)
    {σ : Measure (Matrix (Fin N) r ℝ)} [IsProbabilityMeasure σ] (hσ : Rotation.Invariant σ) {F : Matrix (Fin N) r ℝ → ℝ≥0∞} (mF : Measurable F) :
    ∫⁻ G in {G | gram G ∈ E}, F (arr G * v (gram G)) ∂gauss (Fin N × r) = gauss (Fin N × r) {G | gram G ∈ E} * ∫⁻ U, F U ∂σ := by
  set S : Set (Fin N × r → ℝ) := {G | gram G ∈ E} with hS
  have mS : MeasurableSet S := gram_cont.measurable mE
  by_cases h0 : gauss (Fin N × r) S = 0
  · rw [h0, zero_mul, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  let V : (Fin N × r → ℝ) → Matrix (Fin N) r ℝ := fun G => arr G * v (gram G)
  have hc : IsProbabilityMeasure (ProbabilityTheory.cond (gauss (Fin N × r)) S) := cond_isProbabilityMeasure h0
  have hp : IsProbabilityMeasure ((ProbabilityTheory.cond (gauss (Fin N × r)) S).map V) := Measure.isProbabilityMeasure_map cv.aemeasurable
  have inS : ∀ᵐ G ∂ProbabilityTheory.cond (gauss (Fin N × r)) S, G ∈ S := by
    rw [ProbabilityTheory.cond]
    exact Measure.ae_smul_measure (ae_restrict_mem mS) _
  have inv : Rotation.Invariant ((ProbabilityTheory.cond (gauss (Fin N × r)) S).map V) := by
    refine ⟨?_, fun R hR => ?_⟩
    · have m : MeasurableSet {U : Matrix (Fin N) r ℝ | Uᵀ * U = 1} := Rotation.frames_compact.isClosed.measurableSet
      refine (ae_map_iff cv.aemeasurable m).mpr (inS.mono fun G hG => ?_)
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (arr G)ᵀ, ← Matrix.mul_assoc]
      exact hv _ hG
    · have mR : Measurable fun U : Matrix (Fin N) r ℝ => R * U := (continuous_const.matrix_mul continuous_id).measurable
      refine ⟨mR, ?_⟩
      have t := turn_law (r := r) hR
      have pre : (fun G : Fin N × r → ℝ => (R ⊗ₖ (1 : Mat r)) *ᵥ G) ⁻¹' S = S := by
        ext G; simp only [mem_preimage, hS, mem_ofPred_eq, gram_turn hR]
      have t' : MeasurePreserving (fun G : Fin N × r → ℝ => (R ⊗ₖ (1 : Mat r)) *ᵥ G) (ProbabilityTheory.cond (gauss (Fin N × r)) S) (ProbabilityTheory.cond (gauss (Fin N × r)) S) := by
        have a := (t.restrict_preimage mS)
        rw [pre] at a
        exact ⟨a.measurable, by rw [ProbabilityTheory.cond, Measure.map_smul, a.map_eq]⟩
      have e : (fun U : Matrix (Fin N) r ℝ => R * U) ∘ V = V ∘ fun G : Fin N × r → ℝ => (R ⊗ₖ (1 : Mat r)) *ᵥ G := by
        funext G
        simp only [Function.comp_apply, V, gram_turn hR, arr_turn, Matrix.mul_assoc]
      rw [Measure.map_map mR cv, e, ← Measure.map_map cv t'.measurable, t'.map_eq]
  have q := Rotation.unique inv hσ
  have a : ∫⁻ U, F U ∂σ = ∫⁻ G, F (V G) ∂ProbabilityTheory.cond (gauss (Fin N × r)) S := by rw [← q, lintegral_map mF cv]
  rw [a, ProbabilityTheory.cond, lintegral_smul_measure, smul_eq_mul, ← mul_assoc, ENNReal.mul_inv_cancel h0 (measure_ne_top _ _), one_mul]
end Projection.Gibbs
#print axioms Projection.Gibbs.exists_half
#print axioms Projection.Gibbs.polar
