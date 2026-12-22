import Pursuit.FrameOrbit
/-! Integration of a single infinitesimal rotation under an invariant
law. The same frame cube dominates derivatives along the whole orbit. -/
open Matrix NormedSpace MeasureTheory Set Filter
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
namespace Projection.Rotation
open Projection.Ordered
variable {n r : Type} [Fintype n] [Fintype r] [DecidableEq n] [DecidableEq r]
  [MeasurableSpace (Matrix n r ℝ)] [BorelSpace (Matrix n r ℝ)]
  {μ : Measure (Matrix n r ℝ)} [IsProbabilityMeasure μ]

structure Invariant (μ : Measure (Matrix n r ℝ)) : Prop where
  frame : ∀ᵐ U ∂μ, Uᵀ * U = 1
  left : ∀ R : Mat n, Rᵀ * R = 1 → MeasurePreserving (fun U : Matrix n r ℝ => R*U) μ μ

omit [Fintype r] in
theorem Invariant.int (m : Invariant μ)
    {f : Matrix n r ℝ → ℝ} (h : Continuous f) : Integrable f μ := by
  obtain ⟨C,hC⟩ := bounded h
  exact Integrable.mono' (integrable_const C) h.aestronglyMeasurable
    (m.frame.mono fun U hu => hC U hu)

variable {D : Matrix n r ℝ → Matrix n r ℝ →L[ℝ] ℝ}
    {f : Matrix n r ℝ → ℝ}

omit [MeasurableSpace (Matrix n r ℝ)] [BorelSpace (Matrix n r ℝ)] in
theorem cont (hf : Continuous f) (hd : Continuous D) (V : Matrix n r ℝ) (i j : n) :
    Continuous (fun U => coef U V i j * f U) ∧ Continuous (infinitesimal D f V i j) := by
  have h : Continuous (fun U : Matrix n r ℝ => normal U) :=
    continuous_const.sub (continuous_id.matrix_mul continuous_id.matrix_transpose)
  have e : Continuous (fun U : Matrix n r ℝ => V * Uᵀ) :=
    continuous_const.matrix_mul continuous_id.matrix_transpose
  have a : Continuous (fun U => coef U V) := h.matrix_mul e
  have b : Continuous (fun U => dc U V i j) :=
    ((continuous_const.matrix_mul a).sub (a.matrix_mul continuous_const)).sub
      ((h.matrix_mul continuous_const).matrix_mul e)
  exact ⟨(a.matrix_elem _ _).mul hf,((b.matrix_elem _ _).mul hf).add
    ((a.matrix_elem _ _).mul (hd.clm_apply (continuous_const.matrix_mul continuous_id)))⟩

theorem Invariant.inf (m : Invariant μ)
    (hf : ∀ U, HasFDerivAt f (D U) U) (hd : Continuous D) (V : Matrix n r ℝ) (i j : n) :
    (∫ U, infinitesimal D f V i j U ∂μ) = 0 := by
  obtain ⟨hl,hg⟩ := cont (continuous_iff_continuousAt.mpr (fun U => (hf U).continuousAt)) hd V i j
  let L (U) := coef U V i j * f U
  let G := infinitesimal D f V i j
  let R (t : ℝ) (U : Matrix n r ℝ) := turn i j t * U
  have rot (t) : MeasurePreserving (R t) μ μ := m.left _ (orthogonal i j t).2
  obtain ⟨C,hC⟩ := bounded hg
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ:=μ) (x₀:=(0:ℝ)) (s:=univ)
    (F:=fun t => L ∘ R t) (F':=fun t => G ∘ R t) (bound:=fun _ => C)
    univ_mem (Eventually.of_forall fun t => (hl.measurable.comp (rot t).measurable).aestronglyMeasurable)
    ((rot 0).integrable_comp_of_integrable (m.int hl))
    (hg.measurable.comp (rot 0).measurable).aestronglyMeasurable
    (m.frame.mono fun U hu t _ => hC _ (rotated hu i j t))
    (integrable_const _) (Eventually.of_forall fun U t _ => orbit hf U V i j t)
  have a (t) : (∫ U, (L ∘ R t) U ∂μ) = ∫ U, L U ∂μ :=
    (integral_map (rot t).measurable.aemeasurable hl.aestronglyMeasurable).symm.trans
      (by rw [(rot t).map_eq])
  have b : R 0 = id := by funext U; simp [R,turn_zero]
  have e := h.2
  simp_rw [a,b,Function.comp_id] at e
  exact e.unique (hasDerivAt_const _ _)

end Projection.Rotation
#print axioms Projection.Rotation.Invariant.int
#print axioms Projection.Rotation.cont
#print axioms Projection.Rotation.Invariant.inf
