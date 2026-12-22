import Pursuit.TangentInverse
import Mathlib.Analysis.InnerProductSpace.GramMatrix
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ} {a₁ q₁ : Mat ι}

omit [DecidableEq ι] in
theorem cone_closed : OrderClosedTopology (Mat ι) := by
  constructor
  apply isClosed_le_of_isClosed_nonneg
  have he : {A : Mat ι | 0 ≤ A} =
      {A : Mat ι | star A = A} ∩
        ⋂ x : ι → ℝ, {A : Mat ι | 0 ≤ star x ⬝ᵥ A *ᵥ x} := by
    ext A
    simp only [mem_ofPred_eq,mem_inter_iff,mem_iInter,Matrix.nonneg_iff_posSemidef]
    exact ⟨fun h => ⟨h.isHermitian.eq,h.dotProduct_mulVec_nonneg⟩,
      fun h => PosSemidef.of_dotProduct_mulVec_nonneg h.1 h.2⟩
  rw [he]
  exact (isClosed_eq continuous_star continuous_id).inter (isClosed_iInter fun x =>
    isClosed_le continuous_const
      (continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)))

theorem residual_nonneg (hs : s ∈ Ico (0:ℝ) 1) (hq : IntegrableOn q (Ioc 0 1))
    (h : ∀ t ∈ Ico (0:ℝ) 1, q t ≤ 1) : 0 ≤ C q s := by
  let _ : OrderClosedTopology (Mat ι) := cone_closed
  have hu : tail q s ≤ (1-s) • (1 : Mat ι) := by
    have ht : (∫ _ in Ioc s (1:ℝ), (1 : Mat ι)) = (1-s) • (1 : Mat ι) := by
      rw [setIntegral_const,Measure.real,Real.volume_Ioc,ENNReal.toReal_ofReal
        (sub_nonneg.mpr hs.2.le)]
    rw [←ht]
    refine integral_mono_ae (localInt hs.1 hq) (integrable_const _) ?_
    have hne : ∀ᵐ t : ℝ ∂volume, t ≠ 1 := by rw [ae_iff]; simp
    filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae hne] with t ht h1
    exact h t ⟨hs.1.trans ht.1.le,lt_of_le_of_ne ht.2 h1⟩
  have hm := add_le_add hu (smul_le_smul_of_nonneg_left (h s hs) hs.1)
  rw [←add_smul,sub_add_cancel,one_smul] at hm
  rw [C,sub_sub,sub_nonneg]
  exact hm

theorem pd_of_product {X Y : Mat ι} (h : X * Y = 1) (hn : 0 ≤ Y) :
    Y.PosDef ∧ X.PosDef := by
  have hy := (Matrix.nonneg_iff_posSemidef.mp hn).posDef_iff_isUnit.mpr
    (IsUnit.of_mul_eq_one X (mul_eq_one_comm.mp h))
  exact ⟨hy,by rw [←Matrix.inv_eq_left_inv h]; exact hy.inv⟩

end Projection.Ordered
#print axioms Projection.Ordered.residual_nonneg
#print axioms Projection.Ordered.pd_of_product
