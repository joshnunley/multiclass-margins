import Pursuit.Predict
/-! The cost of a random vector on a grid of dates, for functions. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

theorem sq_tilt {M : Mt r} (hM : M.PosSemidef) : ∃ q : Mt r, q.IsHermitian ∧ q * q = M :=
  ⟨CFC.sqrt M, (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).1,
    CFC.sqrt_mul_sqrt_self M (Matrix.nonneg_iff_posSemidef.mpr hM)⟩

theorem act_nonneg {M : Mt r} (hM : M.PosSemidef) (x : Ev r) : 0 ≤ ⟪x, act M x⟫ := by
  obtain ⟨q, h1, h2⟩ := sq_tilt hM
  rw [← h2, act_mul, ← act_symm h1]; exact real_inner_self_nonneg

section Residual
variable {Ω : Type*} {G G' : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Ev r}

theorem sum_aesm (s : Finset ℕ) (f : ℕ → Ω → Ev r) (h : ∀ i ∈ s, AEStronglyMeasurable[G] (f i) μ) :
    AEStronglyMeasurable[G] (fun ω => ∑ i ∈ s, f i ω) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aestronglyMeasurable_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem ip_int {Y : Ω → Ev r} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) : Integrable (fun ω => ⟪X ω, Y ω⟫) μ := by
  refine (L2.integrable_inner (𝕜 := ℝ) (hX.toLp X) (hY.toLp Y)).congr ?_
  filter_upwards [hX.coeFn_toLp, hY.coeFn_toLp] with ω h1 h2
  rw [h1, h2]

/-- The class of a conditional mean. -/
theorem proj_coe (hG : G ≤ mΩ) (hX : MemLp X 2 μ) :
    (condExpL2 (Ev r) ℝ hG (hX.toLp X) : Lp (Ev r) 2 μ) =ᵐ[μ] μ[X | G] := hX.condExpL2_ae_eq_condExp hG

theorem cond_memLp (hG : G ≤ mΩ) (hX : MemLp X 2 μ) : MemLp (μ[X | G]) 2 μ :=
  (memLp_congr_ae (proj_coe hG hX)).mp (Lp.memLp _)

theorem cond_toLp (hG : G ≤ mΩ) (hX : MemLp X 2 μ) :
    (cond_memLp hG hX).toLp _ = (condExpL2 (Ev r) ℝ hG (hX.toLp X) : Lp (Ev r) 2 μ) := by
  ext1
  exact (cond_memLp hG hX).coeFn_toLp.trans (proj_coe hG hX).symm

theorem res_memLp (hG : G ≤ mΩ) (hX : MemLp X 2 μ) : MemLp (X - μ[X | G]) 2 μ := hX.sub (cond_memLp hG hX)

/-- A residual is orthogonal to what is known. -/
theorem res_orth (hG : G ≤ mΩ) (hX : MemLp X 2 μ) {w : Ω → Ev r} (hw : MemLp w 2 μ) (hm : AEStronglyMeasurable[G] w μ) :
    ∫ ω, ⟪w ω, (X - μ[X | G]) ω⟫ ∂μ = 0 := by
  rw [← inner_toLp hw (res_memLp hG hX), MemLp.toLp_sub hX (cond_memLp hG hX), cond_toLp hG hX, inner_sub_right, real_inner_comm,
    real_inner_comm (condExpL2 (Ev r) ℝ hG (hX.toLp X) : Lp (Ev r) 2 μ)]
  rw [inner_condExpL2_eq_inner_fun hG _ _ (hm.congr hw.coeFn_toLp.symm), sub_self]

theorem quad_add {Z W : Ω → Ev r} (hZ : MemLp Z 2 μ) (hW : MemLp W 2 μ) {M : Mt r} (hM : M.IsHermitian)
    (h : ∫ ω, ⟪act M (W ω), Z ω⟫ ∂μ = 0) :
    (M * second μ (Z + W)).trace = (M * second μ Z).trace + (M * second μ W).trace := by
  rw [trace_second (hZ.add hW), trace_second hZ, trace_second hW]
  have i1 := ip_int hZ (MemLp.act' hZ M)
  have i2 := ip_int hW (MemLp.act' hW M)
  have i3 := ip_int (MemLp.act' hW M) hZ
  have e (ω) : ⟪(Z + W) ω, act M ((Z + W) ω)⟫ = ⟪Z ω, act M (Z ω)⟫ + ⟪W ω, act M (W ω)⟫ + 2 * ⟪act M (W ω), Z ω⟫ := by
    rw [Pi.add_apply, map_add, inner_add_left, inner_add_right, inner_add_right, act_symm hM (W ω) (Z ω),
      real_inner_comm (act M (W ω)) (Z ω), act_symm hM (W ω) (Z ω)]; ring
  have a1 : ∫ ω, ⟪(Z + W) ω, act M ((Z + W) ω)⟫ ∂μ =
      ∫ ω, (⟪Z ω, act M (Z ω)⟫ + ⟪W ω, act M (W ω)⟫) ∂μ + ∫ ω, 2 * ⟪act M (W ω), Z ω⟫ ∂μ := by
    simp_rw [e]; exact integral_add (i1.add i2) (i3.const_mul 2)
  rw [a1, integral_add i1 i2, integral_const_mul, h, mul_zero, add_zero]

/-- Residuals at two dates. -/
theorem res_split (h : G ≤ G') (hG' : G' ≤ mΩ) (hX : MemLp X 2 μ) {M : Mt r} (hM : M.IsHermitian) :
    (M * second μ (X - μ[X | G])).trace =
      (M * second μ (X - μ[X | G'])).trace + (M * second μ (μ[X | G'] - μ[X | G])).trace := by
  have hG := h.trans hG'
  have hW := (cond_memLp hG' hX).sub (cond_memLp hG hX)
  rw [← quad_add (res_memLp hG' hX) hW hM]
  · congr 3; abel
  · refine res_orth hG' hX (MemLp.act' hW M) ?_
    exact (act M).continuous.comp_aestronglyMeasurable ((stronglyMeasurable_condExp.sub
      (stronglyMeasurable_condExp.mono h)).aestronglyMeasurable)

theorem quad_nonneg (hX : MemLp X 2 μ) {M : Mt r} (hM : M.PosSemidef) : 0 ≤ (M * second μ X).trace := by
  rw [trace_second hX]; exact integral_nonneg fun ω => act_nonneg hM _

theorem quad_le (hX : MemLp X 2 μ) {M : Mt r} {c : ℝ} (hc : ‖act M‖ ≤ c) :
    (M * second μ X).trace ≤ c * ((1 : Mt r) * second μ X).trace := by
  rw [trace_second hX, trace_second hX, ← integral_const_mul]
  refine integral_mono (ip_int hX (MemLp.act' hX M))
    ((ip_int hX (MemLp.act' hX 1)).const_mul c) fun ω => ?_
  have h1 : act (1 : Mt r) (X ω) = X ω := by rw [act, map_one]; rfl
  simp only [h1, real_inner_self_eq_norm_sq]
  refine (real_inner_le_norm _ _).trans ?_
  have := ((act M).le_opNorm (X ω)).trans (mul_le_mul_of_nonneg_right hc (norm_nonneg _))
  nlinarith [norm_nonneg (X ω)]

theorem res_mono (h : G ≤ G') (hG' : G' ≤ mΩ) (hX : MemLp X 2 μ) {M : Mt r} (hM : M.PosSemidef) :
    (M * second μ (X - μ[X | G'])).trace ≤ (M * second μ (X - μ[X | G])).trace := by
  rw [res_split h hG' hX hM.1]
  have := quad_nonneg ((cond_memLp hG' hX).sub (cond_memLp (h.trans hG') hX)) hM
  linarith

theorem res_le (hG : G ≤ mΩ) (hX : MemLp X 2 μ) {M : Mt r} (hM : M.PosSemidef) :
    (M * second μ (X - μ[X | G])).trace ≤ (M * second μ X).trace := by
  have h := quad_add (res_memLp hG hX) (cond_memLp hG hX) hM.1 (res_orth hG hX (MemLp.act' (cond_memLp hG hX) M)
    ((act M).continuous.comp_aestronglyMeasurable stronglyMeasurable_condExp.aestronglyMeasurable))
  rw [sub_add_cancel] at h
  have := quad_nonneg (cond_memLp hG hX) hM
  linarith
end Residual

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Cost of a vector with prices `K` on a grid. -/
def frame (μ : Measure Ω) (K : ℕ → Mt r) (G : ℕ → MeasurableSpace Ω) (N : ℕ) (X : Ω → Ev r) : ℝ :=
  (K 0 * second μ X).trace + ∑ j ∈ Finset.range N, ((K (j + 1) - K j) * second μ (X - μ[X | G j])).trace

variable {G : ℕ → MeasurableSpace Ω} {N : ℕ} {X : Ω → Ev r}

theorem predicts (hG : Monotone G) (hle : ∀ k, G k ≤ mΩ) (hX : MemLp X 2 μ) (hm : AEStronglyMeasurable[G N] X μ) :
    Predicts (actL μ) N (fun k => lpMeas (Ev r) ℝ (G k) 2 μ) (hX.toLp X)
      (fun k => (condExpL2 (Ev r) ℝ (hle k) (hX.toLp X) : Lp (Ev r) 2 μ)) where
  mono i j h v hv := by
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hv ⊢; exact hv.mono (hG h)
  stable k M v hv := by
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hv ⊢
    exact ((act M).continuous.comp_aestronglyMeasurable hv).congr (actL_coe M v).symm
  mem k := (condExpL2 (Ev r) ℝ (hle k) (hX.toLp X)).2
  orth k w hw := by
    rw [mem_lpMeas_iff_aestronglyMeasurable] at hw
    rw [inner_sub_right, real_inner_comm, real_inner_comm (condExpL2 (Ev r) ℝ (hle k) (hX.toLp X) : Lp (Ev r) 2 μ),
      inner_condExpL2_eq_inner_fun (hle k) _ _ hw, sub_self]
  last := by
    ext1
    refine (proj_coe (hle N) hX).trans ((condExp_of_aestronglyMeasurable' (hle N) hm (hX.integrable one_le_two)).trans
      hX.coeFn_toLp.symm)

theorem frame_eq (hle : ∀ k, G k ≤ mΩ) (hX : MemLp X 2 μ) (K : ℕ → Mt r) :
    gridCost (actL μ) K N (hX.toLp X) (fun k => (condExpL2 (Ev r) ℝ (hle k) (hX.toLp X) : Lp (Ev r) 2 μ)) = frame μ K G N X := by
  rw [gridCost, frame, actL_toLp, inner_toLp hX, trace_second hX]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have h := res_memLp (hle j) hX
  rw [trace_second h, ← inner_toLp h (MemLp.act' h _), ← actL_toLp h, MemLp.toLp_sub hX (cond_memLp (hle j) hX), cond_toLp]

variable {R : ℕ → Mt r}

/-- **Optimal controls.** A vector known at the last date is a sum of
predictable terms whose quadratic cost is its cost on the grid. -/
theorem lift (hG : Monotone G) (hle : ∀ k, G k ≤ mΩ) (hX : MemLp X 2 μ) (hm : AEStronglyMeasurable[G N] X μ)
    (hR : ∀ k, (R k).IsHermitian) (hT : ∀ k ≤ N, IsUnit (tail R N k)) :
    ∃ y : ℕ → Ω → Ev r, (∀ i, StronglyMeasurable[G i] (y i)) ∧ (∀ i, MemLp (y i) 2 μ) ∧
      (∀ᵐ ω ∂μ, ∑ i ∈ Finset.range (N + 1), act (R i) (y i ω) = X ω) ∧
      ∑ i ∈ Finset.range (N + 1), ∫ ω, ⟪y i ω, act (R i) (y i ω)⟫ ∂μ = frame μ (fun k => (tail R N k)⁻¹) G N X := by
  have p := predicts hG hle hX hm
  have hK (k) : ((tail R N k)⁻¹).IsHermitian := by
    refine IsHermitian.inv ?_
    unfold tail IsHermitian
    rw [conjTranspose_sum]; exact Finset.sum_congr rfl fun i _ => hR i
  have h1 := rebuild actL_acts p hT
  have h2 := dual_cost actL_acts p hK hT rfl
  rw [frame_eq hle hX] at h2
  set d := dual (actL μ) (fun k => (tail R N k)⁻¹)
    (fun k => (condExpL2 (Ev r) ℝ (hle k) (hX.toLp X) : Lp (Ev r) 2 μ)) with hd
  have hmem (i) : AEStronglyMeasurable[G i] (d i) μ := mem_lpMeas_iff_aestronglyMeasurable.mp (dual_mem p i)
  have hy (i) : d i =ᵐ[μ] (hmem i).mk (d i) := (hmem i).ae_eq_mk
  have hL (i) : MemLp ((hmem i).mk (d i)) 2 μ := (memLp_congr_ae (hy i)).mp (Lp.memLp _)
  have hdL (i) : d i = (hL i).toLp _ := by ext1; exact (hy i).trans (hL i).coeFn_toLp.symm
  refine ⟨fun i => (hmem i).mk (d i), fun i => (hmem i).stronglyMeasurable_mk, hL, ?_, ?_⟩
  · have h3 : (∑ i ∈ Finset.range (N + 1), actL μ (R i) (d i) : Lp (Ev r) 2 μ) =ᵐ[μ] X := by
      rw [h1]; exact hX.coeFn_toLp
    have h4 : ∀ᵐ ω ∂μ, ∀ i, actL μ (R i) (d i) ω = act (R i) ((hmem i).mk (d i) ω) := by
      rw [ae_all_iff]; intro i
      filter_upwards [actL_coe (R i) (d i), hy i] with ω a b
      rw [a, b]
    filter_upwards [h3, h4, Lp.coeFn_finsetSum (Finset.range (N + 1)) fun i => actL μ (R i) (d i)] with ω a b c
    rw [← a, c, Finset.sum_apply]
    exact Finset.sum_congr rfl fun i _ => (b i).symm
  · rw [← h2]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← inner_toLp (hL i) (MemLp.act' (hL i) (R i)), ← actL_toLp (hL i), ← hdL]

/-- **Every predictable representation costs at least the grid cost.** -/
theorem lower (hG : Monotone G) (hle : ∀ k, G k ≤ mΩ) (hX : MemLp X 2 μ) {q : ℕ → Mt r} (hq : ∀ k, (q k).IsHermitian)
    (hT : ∀ k ≤ N, IsUnit (tail (fun k => q k * q k) N k)) {w : ℕ → Ω → Ev r} (hw : ∀ i, MemLp (w i) 2 μ)
    (hm : ∀ i, AEStronglyMeasurable[G i] (w i) μ)
    (hs : ∀ᵐ ω ∂μ, ∑ i ∈ Finset.range (N + 1), act (q i) (w i ω) = X ω) :
    frame μ (fun k => (tail (fun k => q k * q k) N k)⁻¹) G N X ≤
      ∑ i ∈ Finset.range (N + 1), ∫ ω, ‖w i ω‖ ^ 2 ∂μ := by
  have hXm : AEStronglyMeasurable[G N] X μ := by
    refine AEStronglyMeasurable.congr ?_ hs
    refine sum_aesm _ (fun i ω => act (q i) (w i ω)) fun i hi => ?_
    exact (act (q i)).continuous.comp_aestronglyMeasurable ((hm i).mono (hG (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))))
  have p := predicts hG hle hX hXm
  have hK (k) : ((tail (fun k => q k * q k) N k)⁻¹).IsHermitian := by
    refine IsHermitian.inv ?_
    unfold tail IsHermitian
    rw [conjTranspose_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [conjTranspose_mul, (hq i).eq]
  have h := cost_le actL_acts p hK hT rfl hq (fun _ => rfl) (w := fun i => (hw i).toLp _)
    (fun i => mem_lpMeas_iff_aestronglyMeasurable.mpr ((hm i).congr (hw i).coeFn_toLp.symm)) (by
      ext1
      have h4 : ∀ᵐ ω ∂μ, ∀ i, actL μ (q i) ((hw i).toLp _) ω = act (q i) (w i ω) := by
        rw [ae_all_iff]; intro i
        filter_upwards [actL_coe (q i) ((hw i).toLp _), (hw i).coeFn_toLp] with ω a b
        rw [a, b]
      filter_upwards [hX.coeFn_toLp, h4, hs,
        Lp.coeFn_finsetSum (Finset.range (N + 1)) fun i => actL μ (q i) ((hw i).toLp _)] with ω a b c e
      rw [a, e, Finset.sum_apply, ← c]
      exact Finset.sum_congr rfl fun i _ => (b i).symm)
  rw [frame_eq hle hX] at h
  refine h.trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
  rw [← real_inner_self_eq_norm_sq, inner_toLp]
  exact integral_congr_ae (Eventually.of_forall fun ω => real_inner_self_eq_norm_sq _)
end Projection.Law
#print axioms Projection.Law.lift
#print axioms Projection.Law.lower
#print axioms Projection.Law.res_mono
