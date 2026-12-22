import Zero
/-! A Gaussian vector split into a past with covariance `S` and a future with small covariance
`Q = I - S`: the regression of the future on the sum, and the rare event that the future crosses a wall. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

theorem dot_act (M : Mt r) (x : Ev r) : x.ofLp ⬝ᵥ M *ᵥ x.ofLp = ⟪x, act M x⟫ := by
  rw [inner_act', dotProduct]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mulVec, dotProduct, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem char_gau {M : Mt r} (hM : M.PosSemidef) (x : Ev r) : charFun (gau M) x = Complex.exp (((-(⟪x, act M x⟫ / 2) : ℝ) : ℂ)) := by
  rw [gau, charFun_multivariateGaussian hM, dot_act]
  congr 1
  simp

/-- The part of the future that is not explained by the sum. -/
theorem left_psd {S Q : Mt r} (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) : (Q - Q * Q).PosSemidef := by
  have hs : S = 1 - Q := by rw [← h, add_sub_cancel_right]
  have h1 := hS.mul_mul_conjTranspose_same Q
  have h2 := hQ.mul_mul_conjTranspose_same S
  rw [hQ.1.eq] at h1; rw [hS.1.eq] at h2
  have e : Q - Q * Q = Q * S * Q + S * Q * S := by
    rw [hs]; simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul]; abel
  rw [e]; exact h1.add h2

/-- **Regression on the sum.** -/
theorem regress {S Q : Mt r} (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) :
    ((gau S).prod (gau Q)).map (fun p : Ev r × Ev r => (p.1 + p.2, p.2 - act Q (p.1 + p.2))) = (gau 1).prod (gau (Q - Q * Q)) := by
  have hm : Measurable fun p : Ev r × Ev r => (p.1 + p.2, p.2 - act Q (p.1 + p.2)) := by fun_prop
  have := Measure.isProbabilityMeasure_map (μ := (gau S).prod (gau Q)) hm.aemeasurable
  refine charFun_eq_prod_iff.mp fun t => ?_
  have ht : Measurable (toLp 2 : Ev r × Ev r → WithLp 2 (Ev r × Ev r)) := (WithLp.prod_continuous_toLp 2 _ _).measurable
  obtain ⟨u, hu⟩ : ∃ u, u = (ofLp t).1 := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v, v = (ofLp t).2 := ⟨_, rfl⟩
  rw [Measure.map_map ht hm, charFun_apply, integral_map (ht.comp hm).aemeasurable (by fun_prop), ← hu, ← hv, char_gau PosSemidef.one,
    char_gau (left_psd hS hQ h)]
  have e (p : Ev r × Ev r) : Complex.exp (((⟪(toLp 2 ∘ fun p : Ev r × Ev r => (p.1 + p.2, p.2 - act Q (p.1 + p.2))) p, t⟫ : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((⟪p.1, u - act Q v⟫ : ℝ) : ℂ) * Complex.I) * Complex.exp (((⟪p.2, u - act Q v + v⟫ : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
    congr 3
    rw [WithLp.prod_inner_apply, ← hu, ← hv]
    simp only [Function.comp_apply, inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, map_add]
    rw [act_symm hQ.1, act_symm hQ.1]; ring
  simp_rw [e]
  rw [integral_prod_mul (fun x : Ev r => Complex.exp (((⟪x, u - act Q v⟫ : ℝ) : ℂ) * Complex.I)) (fun x : Ev r => Complex.exp (((⟪x, u - act Q v + v⟫ : ℝ) : ℂ) * Complex.I)),
    ← charFun_apply, ← charFun_apply, char_gau hS, char_gau hQ, ← Complex.exp_add, ← Complex.exp_add, ← Complex.ofReal_add, ← Complex.ofReal_add]
  congr 2
  have hs : S = 1 - Q := by rw [← h, add_sub_cancel_right]
  have a1 (x : Ev r) : act (1 : Mt r) x = x := by simp [act]
  have a2 (x : Ev r) : act S x = x - act Q x := by rw [hs, act, map_sub]; show act 1 x - act Q x = _; rw [a1]
  have a3 (x : Ev r) : act (Q - Q * Q) x = act Q x - act Q (act Q x) := by rw [act, map_sub, map_mul]; rfl
  rw [a1, a2, a3]
  simp only [inner_add_left, inner_sub_left, inner_add_right, inner_sub_right, map_add, map_sub]
  have b1 : ⟪act Q v, u⟫ = ⟪u, act Q v⟫ := real_inner_comm _ _
  have b2 : ⟪v, act Q u⟫ = ⟪u, act Q v⟫ := by rw [← act_symm hQ.1, real_inner_comm]
  have b3 : ⟪act Q v, act Q v⟫ = ⟪v, act Q (act Q v)⟫ := act_symm hQ.1 _ _
  have b4 : ⟪act Q v, act Q u⟫ = ⟪u, act Q (act Q v)⟫ := by rw [real_inner_comm, act_symm hQ.1]
  have b5 : ⟪act Q v, act Q (act Q v)⟫ = ⟪v, act Q (act Q (act Q v))⟫ := act_symm hQ.1 _ _
  have b6 : ⟪act Q v, v⟫ = ⟪v, act Q v⟫ := real_inner_comm _ _
  rw [b1, b2, b3, b4, b5]; ring

theorem gau_L (M : Mt r) : MemLp (fun x : Ev r => x) 2 (gau M) := IsGaussian.memLp_two_id

theorem sum_law {S Q : Mt r} (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) :
    ((gau S).prod (gau Q)).map (fun p : Ev r × Ev r => p.1 + p.2) = stdGaussian (Ev r) := by
  have h1 := congrArg (fun m => m.map Prod.fst) (regress hS hQ h)
  rw [Measure.map_map measurable_fst (by fun_prop), Measure.map_fst_prod, measure_univ, one_smul, gau_one] at h1
  exact h1

/-- The correlation of a function of the sum with the future. -/
theorem future_corr {S Q : Mt r} (hS : S.PosSemidef) (hQ : Q.PosSemidef) (h : S + Q = 1) {f : Ev r → Ev r} (hf : MemLp f 2 (stdGaussian (Ev r))) : Integrable (fun p : Ev r × Ev r => ⟪f (p.1 + p.2), p.2⟫) ((gau S).prod (gau Q)) ∧
    ∫ p : Ev r × Ev r, ⟪f (p.1 + p.2), p.2⟫ ∂((gau S).prod (gau Q)) = ∫ z, ⟪f z, act Q z⟫ ∂(stdGaussian (Ev r)) := by
  have hf' : MemLp f 2 (gau 1) := by rw [gau_one]; exact hf
  let F (q : Ev r × Ev r) : ℝ := ⟪f q.1, q.2⟫ + ⟪f q.1, act Q q.1⟫
  have i1 : Integrable (fun q : Ev r × Ev r => ⟪f q.1, q.2⟫) ((gau 1).prod (gau (Q - Q * Q))) := ip_int (hf'.comp_fst _) ((gau_L _).comp_snd _)
  have i2 : Integrable (fun q : Ev r × Ev r => ⟪f q.1, act Q q.1⟫) ((gau 1).prod (gau (Q - Q * Q))) :=
    ip_int (hf'.comp_fst _) (MemLp.act' ((gau_L 1).comp_fst _) Q)
  have hF : Integrable F ((gau 1).prod (gau (Q - Q * Q))) := i1.add i2
  have hT : Measurable fun p : Ev r × Ev r => (p.1 + p.2, p.2 - act Q (p.1 + p.2)) := by fun_prop
  have e : (fun p : Ev r × Ev r => ⟪f (p.1 + p.2), p.2⟫) = F ∘ fun p : Ev r × Ev r => (p.1 + p.2, p.2 - act Q (p.1 + p.2)) := by
    funext p; simp only [F, Function.comp_apply]; rw [← inner_add_right, sub_add_cancel]
  have hr := regress hS hQ h
  refine ⟨by rw [e]; rw [← hr] at hF; exact hF.comp_measurable hT, ?_⟩
  have h1 : ∫ p, F p ∂(((gau S).prod (gau Q)).map fun p : Ev r × Ev r => (p.1 + p.2, p.2 - act Q (p.1 + p.2))) = ∫ p : Ev r × Ev r, ⟪f (p.1 + p.2), p.2⟫ ∂((gau S).prod (gau Q)) := by
    rw [integral_map hT.aemeasurable (by rw [hr]; exact hF.aestronglyMeasurable)]
    exact congrArg (fun g => ∫ p, g p ∂((gau S).prod (gau Q))) e.symm
  rw [← h1, hr]
  show ∫ q : Ev r × Ev r, (⟪f q.1, q.2⟫ + ⟪f q.1, act Q q.1⟫) ∂((gau 1).prod (gau (Q - Q * Q))) = _
  have h2 : ∫ q : Ev r × Ev r, ⟪f q.1, q.2⟫ ∂((gau 1).prod (gau (Q - Q * Q))) = 0 := by
    rw [integral_prod _ i1]
    have h3 : ∫ x : Ev r, x ∂(gau (Q - Q * Q)) = 0 := integral_id_multivariateGaussian
    simp only
    simp_rw [integral_inner ((gau_L (Q - Q * Q)).integrable one_le_two), h3, inner_zero_right, integral_zero]
  rw [integral_add i1 i2, h2, zero_add, integral_fun_fst (fun a => ⟪f a, act Q a⟫), gau_one]
  simp

variable (Δ : Simplex r)

/-- A wall value of the past is rarely small. -/
theorem past_slab {S Q : Mt r} (hS : S.PosSemidef) (h : S + Q = 1) (hQ : Q.PosSemidef) (hq : Q.trace ≤ 1 / 2) (t : ℝ) {l j : Fin (r + 1)} (hj : j ≠ l)
    {ε : ℝ} (hε : 0 ≤ ε) : (gau S).real {b | |Δ.wall t l b j| ≤ ε} ≤ 4 * ε := by
  obtain ⟨a, h1, h2⟩ := sq_tilt hS
  have hs : S = 1 - Q := by rw [← h, add_sub_cancel_right]
  have hlow (x : Ev r) : ‖x‖ ^ 2 ≤ 2 * ‖act a x‖ ^ 2 := by
    have a1 : ‖act a x‖ ^ 2 = ⟪x, act S x⟫ := by rw [← h2, act_mul, ← act_symm h1, real_inner_self_eq_norm_sq]
    have a2 : ⟪x, act S x⟫ = ‖x‖ ^ 2 - ⟪x, act Q x⟫ := by
      have : act S x = x - act Q x := by rw [hs, act, map_sub]; show act 1 x - act Q x = _; simp [act]
      rw [this, inner_sub_right, real_inner_self_eq_norm_sq]
    have a3 := quad_le_trace hQ x
    rw [a1, a2]; nlinarith [sq_nonneg ‖x‖]
  have hinj : Function.Injective (act a) := by
    refine (injective_iff_map_eq_zero _).mpr fun x hx => ?_
    have := hlow x
    rw [hx, norm_zero] at this
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm (by linarith) (sq_nonneg _)))
  obtain ⟨u, hu⟩ := (LinearMap.injective_iff_surjective (f := (act a : Ev r →ₗ[ℝ] Ev r))).mp hinj (-Δ.dir l j)
  have hu : act a u = -Δ.dir l j := hu
  have hnu : ‖u‖ ≤ 2 := by
    have := hlow u
    rw [hu, norm_neg, Δ.dir_sq hj] at this
    exact le_of_sq_le_sq (by linarith) zero_le_two
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [map_zero] at hu
    have := Δ.dir_sq hj
    rw [neg_eq_zero.mp hu.symm, norm_zero] at this; norm_num at this
  have hw : Measurable fun b => Δ.wall t l b j := by
    refine (LipschitzWith.of_dist_le_mul (K := 3) fun x y => ?_).continuous.measurable
    rw [Real.dist_eq, dist_eq_norm]; exact Δ.wall_lip x y hj
  have e : gau S = (stdGaussian (Ev r)).map (act a) := by rw [← gau_one, gau_map PosSemidef.one h1, Matrix.mul_one, h2]
  have hA : MeasurableSet {b | |Δ.wall t l b j| ≤ ε} := measurableSet_le hw.abs measurable_const
  rw [e, map_measureReal_apply (act a).continuous.measurable hA]
  have h3 := slab (F := fun y => Δ.wall t l (act a y) j) (hw.comp (act a).continuous.measurable) hu0 one_pos (fun y s hs' => by
    have := Δ.wall_grow (t := t) (act a y) hj hs'
    rw [one_mul, map_add, map_smul, hu, smul_neg, ← sub_eq_add_neg]; exact this) hε
  refine h3.trans ?_
  rw [div_one]; nlinarith
end Multi
#print axioms Multi.regress
#print axioms Multi.future_corr
#print axioms Multi.past_slab
