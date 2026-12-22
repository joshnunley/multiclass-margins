import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
open Set Filter Metric
open scoped Topology RealInnerProductSpace

/-! A support inequality at infinite temperature parameter (the recession
limit) gives approximation by gradients at finite parameter. No finite
Legendre cost of the prescribed test vector is assumed. -/
noncomputable section
namespace Projection.Pressure
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {f : E → ℝ} {D : E → E →L[ℝ] ℝ}
  (hc : ConvexOn ℝ univ f) (h0 : f 0 = 0)
  (hd : ∀ x, HasFDerivAt f (D x) x)

omit [FiniteDimensional ℝ E] in
theorem dilate (hc : ConvexOn ℝ univ f) (h0 : f 0 = 0)
    (x : E) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    f (a • x) / a ≤ f (b • x) / b := by
  have hb := ha.trans_le hab
  have h := hc.2 (mem_univ (b • x)) (mem_univ (0:E))
    (show 0 ≤ a/b from div_nonneg ha.le hb.le)
    (sub_nonneg.mpr ((div_le_one hb).mpr hab))
    (add_sub_cancel _ _)
  rw [smul_smul,div_mul_cancel₀ _ hb.ne',smul_zero,add_zero,
    h0,smul_zero,add_zero,smul_eq_mul] at h
  rw [div_le_div_iff₀ ha hb]
  have h₁ := mul_le_mul_of_nonneg_right h hb.le
  rwa [mul_right_comm,div_mul_cancel₀ _ hb.ne',mul_comm a] at h₁

include hd hc h0
theorem boundary {ε : ℝ} (he : 0 < ε)
    (h : ∀ x, ‖x‖ = 1 → ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ -η < f (a • x) / a) :
    ∃ R : ℝ, 0 < R ∧ ∀ y : E, ‖y‖ = R → -(ε*R) < f y := by
  let U (a : Set.Ioi (0:ℝ)) := {x : E | -ε < f (a.val • x) / a.val}
  have ht : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have ho (a) : IsOpen (U a) := isOpen_lt continuous_const
    ((ht.comp (continuous_const.smul continuous_id)).div_const _)
  have hu : sphere (0:E) 1 ⊆ ⋃ a, U a := by
    intro x hx
    obtain ⟨a,ha,hx⟩ := h x (mem_sphere_zero_iff_norm.mp hx) ε he
    exact mem_iUnion.mpr ⟨⟨a,ha⟩,hx⟩
  have step {a b : Set.Ioi (0:ℝ)} (hab : a ≤ b) : U a ⊆ U b := by
    intro x hx
    exact lt_of_lt_of_le hx (dilate hc h0 x a.property hab)
  have hu' : Directed (fun A B => A ⊆ B) U :=
    fun a b => ⟨max a b,step (le_max_left _ _),step (le_max_right _ _)⟩
  let _ : Nonempty (Set.Ioi (0:ℝ)) := ⟨⟨1,show (0:ℝ) < 1 from zero_lt_one⟩⟩
  obtain ⟨⟨R,hR⟩,hU⟩ := (isCompact_sphere (0:E) 1).elim_directed_cover U ho hu hu'
  change 0 < R at hR
  refine ⟨R,hR,fun y hy => ?_⟩
  have hs : R⁻¹ • y ∈ sphere (0:E) 1 := by
    rw [mem_sphere_zero_iff_norm,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hR),
      hy,inv_mul_cancel₀ hR.ne']
  have hl : -ε < f (R • R⁻¹ • y) / R := hU hs
  rwa [smul_inv_smul₀ hR.ne',lt_div_iff₀ hR,neg_mul] at hl

theorem approximate (h : ∀ x, ‖x‖ = 1 → ∀ η : ℝ, 0 < η → ∃ a : ℝ, 0 < a ∧ -η < f (a • x) / a)
    {ε : ℝ} (he : 0 < ε) : ∃ x, ‖D x‖ < ε := by
  obtain ⟨R,hR,hb⟩ := boundary hc h0 hd (show 0 < ε/4 by linarith) h
  let a := ε / 4 / R
  have ha : 0 < a := div_pos (by linarith) hR
  have ea : a * R = ε / 4 := div_mul_cancel₀ _ hR.ne'
  let g := f + fun x => a * ‖x‖ ^ 2
  have dg (x) := (hd x).add ((hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul a)
  have hg : Continuous g := continuous_iff_continuousAt.mpr fun x => (dg x).continuousAt
  have hmem : (0:E) ∈ closedBall (0:E) R := mem_closedBall_self hR.le
  obtain ⟨x,hx,hmin⟩ := (isCompact_closedBall (0:E) R).exists_isMinOn ⟨_,hmem⟩ hg.continuousOn
  have hi : ‖x‖ < R := by
    rcases (mem_closedBall_zero_iff.mp hx).eq_or_lt with e|e
    · have hm : g x ≤ g 0 := hmin hmem
      simp only [g,Pi.add_apply,h0,norm_zero,e,mul_zero,add_zero,pow_two,← mul_assoc,ea] at hm
      linarith [hb x e]
    exact e
  have hz := (hmin.isLocalMin (closedBall_mem_nhds_of_mem
      (mem_ball_zero_iff.mpr hi))).hasFDerivAt_eq_zero (dg x)
  refine ⟨x,?_⟩
  rw [eq_neg_of_add_eq_zero_left hz,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos ha,
      two_smul,← two_smul ℝ, norm_smul, Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 2),
      innerSL_apply_norm]
  nlinarith [mul_lt_mul_of_pos_left hi ha]

omit hd hc h0 in
theorem test_vector (L : E →L[ℝ] ℝ) (conv : ConvexOn ℝ univ f)
    (z : f 0 = 0) (der : ∀ x, HasFDerivAt f (D x) x)
    (test : ∀ x, ‖x‖ = 1 → ∃ G : ℝ, L x ≤ G ∧
      Tendsto (fun a : ℝ => f (a • x) / a) atTop (𝓝 G)) :
    L ∈ closure (range D) := by
  let g : E → ℝ := f - (L : E → ℝ)
  have diff (x : E) : HasFDerivAt g (D x - L) x := (der x).sub L.hasFDerivAt
  have cv : ConvexOn ℝ univ g := by
    refine ⟨conv.1,?_⟩
    intro x hx y hy a b ha hb hab
    have h := conv.2 hx hy ha hb hab
    simp only [g,Pi.sub_apply,map_add,map_smul,smul_eq_mul,mul_sub] at h ⊢
    linarith
  have h (x : E) (hx : ‖x‖ = 1) (η : ℝ) (he : 0 < η) :
      ∃ a : ℝ, 0 < a ∧ -η < g (a • x) / a := by
    obtain ⟨G,hG,ht⟩ := test x hx
    obtain ⟨a,ha,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (ht.eventually (lt_mem_nhds (show L x - η < G by linarith)))).exists
    refine ⟨a,ha,?_⟩
    change L x - η < f (a • x) / a at hh
    simp only [g,Pi.sub_apply,map_smul,smul_eq_mul,sub_div,mul_div_cancel_left₀ _ ha.ne']
    linarith
  apply Metric.mem_closure_iff.mpr
  intro ε he
  obtain ⟨x,hx⟩ := approximate cv (by simp [g,z]) diff h he
  exact ⟨_,mem_range_self x,by rwa [dist_comm,dist_eq_norm]⟩

end Projection.Pressure
#print axioms Projection.Pressure.test_vector
#print axioms Projection.Pressure.dilate
#print axioms Projection.Pressure.boundary
#print axioms Projection.Pressure.approximate
