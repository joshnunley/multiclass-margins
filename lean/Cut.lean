import Block
/-! The residual of the nearest point displacement near the end of a path, and the cost of
crossing a wall there. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

theorem wall_cont (t : ℝ) {l j : Fin (r + 1)} (hj : j ≠ l) : Continuous fun b => Δ.wall t l b j := by
  refine (LipschitzWith.of_dist_le_mul (K := 3) fun x y => ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]; exact Δ.wall_lip x y hj

theorem same_closed (t : ℝ) (l : Fin (r + 1)) : IsClosed {p : Ev r × Ev r | Δ.Same t l p.1 p.2} := by
  simp only [Simplex.Same, ofPred_forall]
  refine isClosed_iInter fun j => isClosed_iInter fun hj => ?_
  have h1 := (wall_cont Δ t hj).comp continuous_fst (X := Ev r × Ev r)
  have h2 := (wall_cont Δ t hj).comp continuous_snd (X := Ev r × Ev r)
  exact ((isClosed_le continuous_const h1).inter (isClosed_le continuous_const h2)).union
    ((isClosed_le h1 continuous_const).inter (isClosed_le h2 continuous_const))

/-- The far end of the segment from the second completion through the first. -/
def far (β : ℝ) (b w w' : Ev r) : Ev r := (b + w) + β • (w - w')

open Classical in
/-- The squared distance of two completions when the segment between them bends. -/
def kink (t β : ℝ) (l : Fin (r + 1)) (p : Ev r × (Ev r × Ev r)) : ℝ :=
  if Δ.Same t l (p.1 + p.2.2) (far β p.1 p.2.1 p.2.2) then 0 else ‖p.2.1 - p.2.2‖ ^ 2

theorem kink_nonneg (t β : ℝ) (l : Fin (r + 1)) (p : Ev r × (Ev r × Ev r)) : 0 ≤ kink Δ t β l p := by
  unfold kink; split_ifs <;> positivity

theorem kink_le (t β : ℝ) (l : Fin (r + 1)) (p : Ev r × (Ev r × Ev r)) : kink Δ t β l p ≤ ‖p.2.1 - p.2.2‖ ^ 2 := by
  unfold kink; split_ifs
  · positivity
  · exact le_rfl

theorem kink_meas (t β : ℝ) (l : Fin (r + 1)) : Measurable (kink Δ t β l) := by
  refine Measurable.ite ?_ measurable_const (by fun_prop)
  have hc : Continuous fun p : Ev r × (Ev r × Ev r) => (p.1 + p.2.2, far β p.1 p.2.1 p.2.2) := by unfold far; fun_prop
  exact ((same_closed Δ t l).preimage hc).measurableSet

open Classical in
/-- A bend forces a wall value of the past to be small. -/
theorem kink_wall (t : ℝ) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (l : Fin (r + 1)) (p : Ev r × (Ev r × Ev r)) :
    kink Δ t β l p ≤ ∑ j ∈ Finset.univ.erase l, ‖p.2.1 - p.2.2‖ ^ 2 *
      {b | |Δ.wall t l b j| ≤ 9 * (‖p.2.1‖ + ‖p.2.2‖)}.indicator (fun _ => 1) p.1 := by
  have hn (j) : 0 ≤ ‖p.2.1 - p.2.2‖ ^ 2 * {b | |Δ.wall t l b j| ≤ 9 * (‖p.2.1‖ + ‖p.2.2‖)}.indicator (fun _ => (1:ℝ)) p.1 :=
    mul_nonneg (sq_nonneg _) (indicator_nonneg (fun _ _ => zero_le_one) _)
  unfold kink; split_ifs with h
  · exact Finset.sum_nonneg fun j _ => hn j
  · obtain ⟨j, hj, hw⟩ := Δ.crossing h
    refine le_trans (le_of_eq ?_) (Finset.single_le_sum (fun j _ => hn j) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
    rw [indicator_of_mem, mul_one]
    have a1 := Δ.wall_lip (t := t) p.1 (p.1 + p.2.2) hj
    have a2 : ‖p.1 - (p.1 + p.2.2)‖ = ‖p.2.2‖ := by rw [sub_add_cancel_left, norm_neg]
    have a3 : (p.1 + p.2.2) - far β p.1 p.2.1 p.2.2 = -((1 + β) • (p.2.1 - p.2.2)) := by unfold far; module
    have a4 := norm_sub_le p.2.1 p.2.2
    rw [a3, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ 1 + β by linarith)] at hw
    rw [a2] at a1
    have a5 := abs_sub_abs_le_abs_sub (Δ.wall t l p.1 j) (Δ.wall t l (p.1 + p.2.2) j)
    show |Δ.wall t l p.1 j| ≤ _
    nlinarith [norm_nonneg (p.2.1 - p.2.2), norm_nonneg p.2.1, norm_nonneg p.2.2]

/-- The constant for a bend. -/
def bend (r : ℕ) : ℝ := 36 * r * ∫ p : Ev r × Ev r, (‖p.1‖ + ‖p.2‖) ^ 3 ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r)))

theorem cube_int : Integrable (fun p : Ev r × Ev r => (‖p.1‖ + ‖p.2‖) ^ 3) ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : (x + y) ^ 3 ≤ 4 * x ^ 3 + 4 * y ^ 3 := by nlinarith [mul_nonneg (add_nonneg hx hy) (sq_nonneg (x - y))]
  refine Integrable.mono' (((norm_pow_int (E := Ev r) 3).comp_fst _ |>.const_mul 4).add ((norm_pow_int (E := Ev r) 3).comp_snd _ |>.const_mul 4))
    (by fun_prop) (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact h _ _ (norm_nonneg _) (norm_nonneg _)

theorem bend_nonneg (r : ℕ) : 0 ≤ bend r := mul_nonneg (by positivity) (integral_nonneg fun _ => by positivity)

section Measure
variable {S Q : Mt r} (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1)

theorem diff_int (S Q : Mt r) : Integrable (fun p : Ev r × (Ev r × Ev r) => ‖p.2.1 - p.2.2‖ ^ 2) ((gau S).prod ((gau Q).prod (gau Q))) := by
  have h1 : MemLp (fun p : Ev r × Ev r => p.1 - p.2) 2 ((gau Q).prod (gau Q)) := ((gau_L Q).comp_fst _).sub ((gau_L Q).comp_snd _)
  exact (h1.comp_snd (gau S)).integrable_norm_pow'

theorem kink_int (t β : ℝ) (l : Fin (r + 1)) : Integrable (kink Δ t β l) ((gau S).prod ((gau Q).prod (gau Q))) :=
  (diff_int S Q).mono' (kink_meas Δ t β l).aestronglyMeasurable (Eventually.of_forall fun p => by
    rw [Real.norm_eq_abs, abs_of_nonneg (kink_nonneg Δ t β l p)]; exact kink_le Δ t β l p)

include hS hQ h in
/-- **Bends are rare**: their contribution is of order three halves in the remaining covariance. -/
theorem kink_small (hq : Q.trace ≤ 1 / 2) (t : ℝ) {β : ℝ} (h0 : 0 ≤ β) (h1 : β ≤ 1) (l : Fin (r + 1)) :
    ∫ p, kink Δ t β l p ∂((gau S).prod ((gau Q).prod (gau Q))) ≤ bend r * (Q.trace * Real.sqrt Q.trace) := by
  classical
  rw [integral_prod_symm _ (kink_int Δ t β l)]
  obtain ⟨a, a1, a2⟩ := sq_tilt hQ
  have e : gau Q = (stdGaussian (Ev r)).map (act a) := by rw [← gau_one, gau_map PosSemidef.one a1, Matrix.mul_one, a2]
  have hma : Measurable (act a) := (act a).continuous.measurable
  have e2 : (gau Q).prod (gau Q) = ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))).map (Prod.map (act a) (act a)) := by
    rw [e, Measure.map_prod_map _ _ hma hma]
  have hin (w : Ev r × Ev r) : ∫ b, kink Δ t β l (b, w) ∂(gau S) ≤ 36 * r * (‖w.1‖ + ‖w.2‖) ^ 3 := by
    set ε := 9 * (‖w.1‖ + ‖w.2‖) with hε
    have hε0 : 0 ≤ ε := by positivity
    have hA (j) (hj : j ∈ Finset.univ.erase l) : MeasurableSet {b | |Δ.wall t l b j| ≤ ε} :=
      measurableSet_le (wall_cont Δ t (Finset.ne_of_mem_erase hj)).measurable.abs measurable_const
    have hi (j) (hj : j ∈ Finset.univ.erase l) : Integrable (fun b => ‖w.1 - w.2‖ ^ 2 * {b | |Δ.wall t l b j| ≤ ε}.indicator (fun _ => (1:ℝ)) b) (gau S) :=
      ((integrable_const (1:ℝ)).indicator (hA j hj)).const_mul _
    have b1 := integral_mono_of_nonneg (μ := gau S) (Eventually.of_forall fun b => kink_nonneg Δ t β l (b, w)) (integrable_finsetSum _ hi)
      (Eventually.of_forall fun b => kink_wall Δ t h0 h1 l (b, w))
    refine b1.trans ?_
    rw [integral_finsetSum _ hi]
    have b2 : ∀ j ∈ Finset.univ.erase l, ∫ b, ‖w.1 - w.2‖ ^ 2 * {b | |Δ.wall t l b j| ≤ ε}.indicator (fun _ => (1:ℝ)) b ∂(gau S) ≤ 36 * (‖w.1‖ + ‖w.2‖) ^ 3 := by
      intro j hj
      rw [integral_const_mul, integral_indicator_const _ (hA j hj), smul_eq_mul, mul_one]
      have b3 := past_slab Δ hS h hQ hq t (Finset.ne_of_mem_erase hj) hε0
      have b4 := norm_sub_le w.1 w.2
      have b5 := pow_le_pow_left₀ (norm_nonneg _) b4 2
      calc ‖w.1 - w.2‖ ^ 2 * (gau S).real {b | |Δ.wall t l b j| ≤ ε} ≤ (‖w.1‖ + ‖w.2‖) ^ 2 * (4 * ε) := mul_le_mul b5 b3 measureReal_nonneg (by positivity)
        _ = _ := by rw [hε]; ring
    refine (Finset.sum_le_sum b2).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ l), Finset.card_univ, Fintype.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]; ring
  have hm3 : AEStronglyMeasurable (fun w : Ev r × Ev r => ∫ b, kink Δ t β l (b, w) ∂(gau S)) ((gau Q).prod (gau Q)) := (kink_int Δ t β l).integral_prod_right.aestronglyMeasurable
  rw [e2] at hm3 ⊢
  rw [integral_map (hma.prodMap hma).aemeasurable hm3]
  have hq0 := hQ.trace_nonneg
  have hs := Real.sqrt_nonneg Q.trace
  have key (g : Ev r × Ev r) : ∫ b, kink Δ t β l (b, Prod.map (act a) (act a) g) ∂(gau S) ≤ 36 * r * (Q.trace * Real.sqrt Q.trace) * (‖g.1‖ + ‖g.2‖) ^ 3 := by
    refine (hin _).trans ?_
    have c1 (x : Ev r) : ‖act a x‖ ≤ Real.sqrt Q.trace * ‖x‖ := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, Real.sq_sqrt hq0]; exact act_le_trace a1 a2 x
    have c2 : ‖act a g.1‖ + ‖act a g.2‖ ≤ Real.sqrt Q.trace * (‖g.1‖ + ‖g.2‖) := by rw [mul_add]; exact add_le_add (c1 _) (c1 _)
    have c3 := pow_le_pow_left₀ (by positivity) c2 3
    have c4 : Real.sqrt Q.trace ^ 3 = Q.trace * Real.sqrt Q.trace := by rw [pow_succ, Real.sq_sqrt hq0]
    rw [mul_pow, c4] at c3
    calc 36 * r * (‖act a g.1‖ + ‖act a g.2‖) ^ 3 ≤ 36 * r * (Q.trace * Real.sqrt Q.trace * (‖g.1‖ + ‖g.2‖) ^ 3) := mul_le_mul_of_nonneg_left c3 (by positivity)
      _ = _ := by ring
  refine (integral_mono_of_nonneg (Eventually.of_forall fun g => integral_nonneg fun b => kink_nonneg Δ t β l _) (cube_int.const_mul _) (Eventually.of_forall key)).trans (le_of_eq ?_)
  rw [integral_const_mul, bend]; ring

/-- The prediction of the displacement from the past. -/
def guess (Q : Mt r) (t : ℝ) (l : Fin (r + 1)) (b : Ev r) : Ev r := ∫ w, Δ.push t l (b + w) ∂(gau Q)

theorem push_slice (Q : Mt r) (t : ℝ) (l : Fin (r + 1)) (b : Ev r) : MemLp (fun w => Δ.push t l (b + w)) 2 (gau Q) := by
  refine (((memLp_const ‖b‖).add (gau_L Q).norm).add (memLp_const |t|)).mono (Δ.push_cont.comp (continuous_const.add continuous_id)).aestronglyMeasurable
    (Eventually.of_forall fun w => ((push_size Δ t l _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans (le_abs_self _))

theorem guess_meas (Q : Mt r) (t : ℝ) (l : Fin (r + 1)) : Measurable (guess Δ Q t l) :=
  ((Δ.push_cont.comp (continuous_fst.add continuous_snd)).stronglyMeasurable.integral_prod_right' (ν := gau Q)).measurable
end Measure
end Multi
#print axioms Multi.kink_small
