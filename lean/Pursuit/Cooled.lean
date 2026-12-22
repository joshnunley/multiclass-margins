import Pursuit.Cool
/-! The cooling limit. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ}

theorem gau_zero : gau (0 : Mt r) = Measure.dirac 0 := by
  rw [gau, multivariateGaussian, CFC.sqrt_zero, map_zero]
  have : (fun x : Ev r => (0 : Ev r) + (0 : Ev r →L[ℝ] Ev r) x) = fun _ => 0 := by funext x; simp
  rw [this, Measure.map_const]; simp

theorem lm_dirac {F : Type*} [MeasurableSpace F] (m : ℝ) {f : F → ℝ} (hf : Measurable f) (x : F) :
    lm m (Measure.dirac x) f = f x := by
  unfold lm
  split_ifs with h
  · exact integral_dirac' _ _ hf.stronglyMeasurable
  · have hm : Measurable fun g => Real.exp (m * f g) := by fun_prop
    have e : ∫ g, Real.exp (m * f g) ∂(Measure.dirac x) = Real.exp (m * f x) := integral_dirac' _ _ hm.stronglyMeasurable
    rw [e, Real.log_exp, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

namespace Sched
variable {S : Sched r} {x : ℝ} (hx : S.Small x)

variable (S) in
/-- The steps of the approximation before the terminal one. -/
def stepX (x : ℝ) (k : ℕ) : ℝ × Measure (Ev r) := (S.lamX x k, gau (S.aX x k))

theorem Small.path_steps : hx.path.steps.map (fun s => (x⁻¹ * s.1, s.2)) =
    (0, gau 0) :: ((List.range S.m).map (S.stepX x) ++ [(x⁻¹, gau (x • S.CX x))]) := by
  rw [← hx.path.sched_steps (_root_.inv_pos.mpr hx.pos)]
  show (List.range (S.m + 1 + 1)).map (fun j => (x⁻¹ * hx.path.tm j,
    gau (hx.path.jump j + if j = S.m + 1 then 1 - hx.path.q (Fin.last hx.path.l) else 0))) = _
  rw [List.range_succ, List.map_append, List.range_succ_eq_map, List.map_cons, List.map_map, List.cons_append]
  congr 1
  · rw [hx.path.tm_zero, mul_zero, hx.path_jump_zero, if_neg (by omega), add_zero]
  congr 1
  · refine List.map_congr_left fun k hk => ?_
    have hk' := List.mem_range.mp hk
    simp only [Function.comp, Nat.succ_eq_add_one]
    rw [hx.path_tm hk', hx.path_jump_succ hk', if_neg (by omega), add_zero]
    show (x⁻¹ * (x * S.lamX x k), _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hx.pos.ne', one_mul]; rfl
  · rw [List.map_singleton, if_pos rfl, hx.path_last, hx.path.tm_out (Nat.lt_succ_self S.m), mul_one,
      hx.path.jump_out (Nat.lt_succ_self S.m), zero_add]

variable (S) in
/-- Error of one step of the approximation. -/
def errX (L B x : ℝ) (j : ℕ) : ℝ := massErr (S.lam j) B ((j + 1) * x) +
  Real.exp (2 * S.Lam * B) * (L * ‖act (S.T x) - act 1‖ * ∫ g, ‖g‖ ∂(gau (S.a j)))

theorem errX_tendsto (S : Sched r) (L B : ℝ) (j : ℕ) : Tendsto (fun x => S.errX L B x j) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ => massErr (S.lam j) B ((j + 1) * x)) (𝓝 0) (𝓝 0) := by
    refine (massErr_tendsto _ _).comp ?_
    have : Continuous fun x : ℝ => ((j:ℝ) + 1) * x := by fun_prop
    simpa using this.tendsto 0
  have h2 : Tendsto (fun x => ‖act (S.T x) - act 1‖) (𝓝 0) (𝓝 0) := by
    have hc : Continuous fun M : Mt r => act M :=
      LinearMap.continuous_of_finiteDimensional ((toEuclideanCLM (n := Fin r) (𝕜 := ℝ)).toAlgEquiv.toLinearMap)
    have h3 : Continuous fun x => ‖act (S.T x) - act 1‖ := ((hc.comp S.T_cont).sub continuous_const).norm
    have h4 : S.T 0 = 1 := by simp [T]
    have := h3.tendsto 0
    rwa [h4, sub_self, norm_zero] at this
  have h3 := h1.add (((h2.const_mul L).mul_const (∫ g, ‖g‖ ∂(gau (S.a j)))).const_mul (Real.exp (2 * S.Lam * B)))
  simp only [mul_zero, zero_mul, add_zero] at h3
  exact h3.mono_left nhdsWithin_le_nhds

include hx in
theorem Small.step_close {L B : ℝ} (hL : 0 ≤ L) {j : ℕ} (hj : j < S.m) {f : Ev r → ℝ} (hf : Tame L B f) (y : Ev r) :
    lm (S.stepX x j).1 (S.stepX x j).2 (fun g => f (y + g)) ≤
      lm (S.lam j) (gau (S.a j)) (fun g => f (y + g)) + S.errX L B x j := by
  have h1 := lm_cov hL (S.lamX_pos hx.pos j).le (S.lamX_le hx.one hj) (S.psd j) (S.T_herm x) hf y
  have h2 := lm_mass (γ := gau (S.a j)) (δ := (j + 1) * x) (S.nonneg j) (by have := hx.pos; positivity) (hf.bdd_shift y)
    fun _ => hf.bdd _
  unfold errX stepX
  simp only [aX] at h1 ⊢
  unfold lamX at h1 ⊢
  linarith

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ] {ρ : Measure Θ} [IsProbabilityMeasure ρ] {L B : ℝ} {H : Joint Θ r → ℝ}

variable (S) in
/-- Total error of the approximation. -/
def errT (L B x : ℝ) : ℝ := ((List.range S.m).map (S.errX L B x)).sum + (2 * B * x + x * (r * Real.log (√(x⁻¹))))

theorem errT_tendsto (S : Sched r) (L B : ℝ) : Tendsto (S.errT L B) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun x => ((List.range S.m).map (S.errX L B x)).sum) (𝓝[>] 0) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.range S.m) fun j _ => errX_tendsto S L B j
    rw [Finset.sum_const_zero] at h
    exact h.congr fun x => rfl
  have h2 : Tendsto (fun x : ℝ => 2 * B * x + x * (r * Real.log (√(x⁻¹)))) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous fun x : ℝ => 2 * B * x - r / 2 * (x * Real.log x) :=
      (continuous_const.mul continuous_id).sub (continuous_const.mul Real.continuous_mul_log)
    have h3 := (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [mul_zero, zero_mul, sub_zero] at h3
    refine h3.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hx' : (0:ℝ) < x := hx
    rw [Real.log_sqrt (inv_nonneg.mpr hx'.le), Real.log_inv]; ring
  have := h1.add h2
  rwa [add_zero] at this

theorem Small.chain_le (hL : 0 ≤ L) (hH : BL L B H) (θ : Θ) :
    chain (hx.path.steps.map fun s => (x⁻¹ * s.1, s.2)) (fun z => H (toLp 2 (θ, z))) 0 ≤
      chain (coarse S.lam S.a S.m) (fun z => push S.final H (toLp 2 (θ, z))) 0 + S.errT L B x := by
  have hp := push_BL S.pos.posSemidef hH
  have hg : Good ((List.range S.m).map (S.stepX x)) := fun s hs => by
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
    exact ⟨(S.lamX_pos hx.pos j).le, by unfold stepX; infer_instance⟩
  have hg1 : Good [(x⁻¹, gau (x • S.CX x))] := fun s hs => by
    rw [List.mem_singleton] at hs; subst hs; exact ⟨(_root_.inv_pos.mpr hx.pos).le, inferInstance⟩
  have hf := hH.section θ
  have hf1 := chain_tame hf hg1
  have hf2 := chain_tame hf1 hg
  rw [hx.path_steps, chain, chain_append]
  show lm 0 (gau 0) (fun g => chain ((List.range S.m).map (S.stepX x))
      (chain [(x⁻¹, gau (x • S.CX x))] fun z => H (toLp 2 (θ, z))) (0 + g)) ≤ _
  have e0 : lm 0 (gau 0) (fun g => chain ((List.range S.m).map (S.stepX x))
      (chain [(x⁻¹, gau (x • S.CX x))] fun z => H (toLp 2 (θ, z))) (0 + g)) =
      chain ((List.range S.m).map (S.stepX x)) (chain [(x⁻¹, gau (x • S.CX x))] fun z => H (toLp 2 (θ, z))) 0 := by
    rw [gau_zero, lm_dirac 0 (hf2.bdd_shift 0).1, add_zero]
  rw [e0]
  have h1 : chain ((List.range S.m).map (S.stepX x)) (chain [(x⁻¹, gau (x • S.CX x))] fun z => H (toLp 2 (θ, z))) 0 ≤
      chain ((List.range S.m).map (S.stepX x)) (fun z => push S.final H (toLp 2 (θ, z))) 0 +
        (2 * B * x + x * (r * Real.log (√(x⁻¹)))) := by
    refine Projection.Law.chain_le hf1 (hp.section θ) hg fun u => ?_
    have h2 := last_step (_root_.inv_pos.mpr hx.pos) hx.pos hx.one S.pos (S.CX_pos hx.pos.le hx.fin) (S.CX_le hx.pos.le) hH θ (0 + u)
    rw [inv_inv] at h2
    exact h2
  have h3 := chain_close (L := L) (B := B) (st := fun j => (S.lam j, gau (S.a j))) (st' := S.stepX x)
    (fun j => ⟨S.nonneg j, inferInstance⟩) (fun j => ⟨(S.lamX_pos hx.pos j).le, by unfold stepX; infer_instance⟩)
    (e := S.errX L B x) (js := List.range S.m)
    (fun j hj f hf y => hx.step_close hL (List.mem_range.mp hj) hf y) _ (hp.section θ) 0
  unfold errT coarse
  linarith

/-- **The cooled value** is at most half the budget plus the recursion of the
schedule with the best terminal push. -/
theorem cooled (S : Sched r) {α u : ℝ} (hα : 0 < α) (hu : u ^ 2 = α⁻¹) (hreg : Regular (perRow (r := r) α ρ)) (hH : BL L B H) :
    zeroT (perRow α ρ) H ≤ u ^ 2 / 2 * S.budget + value (coarse S.lam S.a S.m) ρ (push S.final H) := by
  wlog hL : 0 ≤ L generalizing L
  · exact this (hH.mono (le_max_left L 0) le_rfl) (le_max_right _ _)
  have hp := push_BL S.pos.posSemidef hH
  have hgc := coarse_good S.nonneg S.a S.m
  have hbdd {G : Joint Θ r → ℝ} {L' B' : ℝ} (hG : BL L' B' G) :
      BddBelow (range fun p : Path r => p.A / α + value p.steps ρ G) := by
    refine ⟨-B', ?_⟩
    rintro _ ⟨p, rfl⟩
    have h1 := (abs_le.mp (value_bound (ρ := ρ) hG p.steps_good)).1
    have h2 := div_nonneg p.A_nonneg hα.le
    simp only; linarith
  have h1 : ∀ᶠ x in 𝓝[>] (0:ℝ), perRow α ρ (fun w => x⁻¹ * H w) / x⁻¹ ≤
      u ^ 2 / 2 * (x * (r * Real.log x + Real.log (S.CX x).det) + ∑ j ∈ Finset.range S.m, S.spendX x j) +
        (value (coarse S.lam S.a S.m) ρ (push S.final H) + S.errT L B x) := by
    filter_upwards [S.small_eventually] with x hx
    have hxi := _root_.inv_pos.mpr hx.pos
    have a1 : perRow α ρ (fun w => x⁻¹ * H w) ≤ hx.path.A / α + value hx.path.steps ρ fun w => x⁻¹ * H w :=
      ciInf_le (hbdd (hH.scale x⁻¹)) hx.path
    have a2 : x * value hx.path.steps ρ (fun w => x⁻¹ * H w) =
        ∫ θ, chain (hx.path.steps.map fun s => (x⁻¹ * s.1, s.2)) (fun z => H (toLp 2 (θ, z))) 0 ∂ρ := by
      rw [value, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun θ => ?_)
      have := chain_scale hxi hx.path.steps (fun z => H (toLp 2 (θ, z))) 0
      rw [inv_inv] at this
      exact this.symm
    have a3 : ∫ θ, chain (hx.path.steps.map fun s => (x⁻¹ * s.1, s.2)) (fun z => H (toLp 2 (θ, z))) 0 ∂ρ ≤
        value (coarse S.lam S.a S.m) ρ (push S.final H) + S.errT L B x := by
      have g1 : Good (hx.path.steps.map fun s => (x⁻¹ * s.1, s.2)) := fun s hs => by
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hs
        exact ⟨mul_nonneg hxi.le (hx.path.steps_good t ht).1, (hx.path.steps_good t ht).2⟩
      have i1 := (hH.recursion g1).integrable ρ
      have i2 := (hp.recursion hgc).integrable ρ
      calc _ ≤ ∫ θ, (chain (coarse S.lam S.a S.m) (fun z => push S.final H (toLp 2 (θ, z))) 0 + S.errT L B x) ∂ρ :=
            integral_mono i1 (i2.add (integrable_const _)) fun θ => hx.chain_le hL hH θ
        _ = _ := by rw [integral_add i2 (integrable_const _)]; simp [value]
    rw [div_inv_eq_mul, mul_comm]
    have a4 := mul_le_mul_of_nonneg_left a1 hx.pos.le
    rw [mul_add, a2] at a4
    have a5 : x * (hx.path.A / α) = u ^ 2 / 2 * (x * (2 * hx.path.A)) := by rw [hu]; field_simp
    rw [a5, hx.path_cost] at a4
    linarith
  have h2 := (hreg.zero_tendsto hH).comp tendsto_inv_nhdsGT_zero
  have h3 := (S.path_cost_tendsto.const_mul (u ^ 2 / 2)).add ((errT_tendsto S L B).const_add
    (value (coarse S.lam S.a S.m) ρ (push S.final H)))
  rw [add_zero] at h3
  exact le_of_tendsto_of_tendsto h2 h3 h1
end Sched
end Projection.Law
#print axioms Projection.Law.Sched.cooled
