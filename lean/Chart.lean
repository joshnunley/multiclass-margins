import Room
/-! Finite laws of rows with small errors in all their tests have traced laws as limits. So if no
traced law exists, the errors cannot be small. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal BoundedContinuousFunction
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Rows gauss Schedule probe)
variable {r : ℕ} (Δ : Simplex r)

/-- A continuous indicator of a vertex. -/
def bump (l : Fin (r + 1)) (x : Fin r → ℝ) : ℝ := max 0 (1 - ‖toLp 2 x - Δ.v l‖)

theorem bump_cont (l : Fin (r + 1)) : Continuous (bump Δ l) :=
  continuous_const.max (continuous_const.sub ((PiLp.continuous_toLp 2 _).sub continuous_const).norm)
theorem bump_nonneg (l : Fin (r + 1)) (x : Fin r → ℝ) : 0 ≤ bump Δ l x := le_max_left _ _
theorem bump_le (l : Fin (r + 1)) (x : Fin r → ℝ) : bump Δ l x ≤ 1 := max_le zero_le_one (by linarith [norm_nonneg (toLp 2 x - Δ.v l)])
theorem bump_v (l j : Fin (r + 1)) : bump Δ l (ofLp (Δ.v j)) = if j = l then 1 else 0 := by
  rw [bump, toLp_ofLp]
  split_ifs with h
  · subst h; simp
  · have h1 : ‖Δ.v j - Δ.v l‖ = √2 := Δ.dir_norm (l := j) (j := l) (Ne.symm h)
    rw [h1]
    exact max_eq_left (by linarith [Real.one_lt_sqrt_two])

theorem exit_cont (u : ℝ) {J : ℕ} : Continuous (exit (r := r) u (J := J)) := by
  refine (PiLp.continuous_toLp 2 _).comp (Continuous.add (by fun_prop) (Continuous.const_smul (continuous_finsetSum _ fun j _ => ?_) u))
  split_ifs <;> fun_prop

/-- The squared distance of the output to the cone of its label, as a continuous function. -/
def fault (t u : ℝ) {J : ℕ} (x : Rows r (J + 1)) : ℝ := ∑ l, bump Δ l (x.2 0) * ‖Δ.push t l (exit u x)‖ ^ 2

theorem fault_cont (t u : ℝ) {J : ℕ} : Continuous (fault Δ t u (J := J)) := by
  refine continuous_finsetSum _ fun l _ => ?_
  exact ((bump_cont Δ l).comp ((continuous_apply 0).comp continuous_snd)).mul (((Δ.push_cont (t := t) (l := l)).comp (exit_cont u)).norm.pow 2)

theorem fault_nonneg (t u : ℝ) {J : ℕ} (x : Rows r (J + 1)) : 0 ≤ fault Δ t u x :=
  Finset.sum_nonneg fun l _ => mul_nonneg (bump_nonneg Δ l _) (sq_nonneg _)

theorem fault_v {t u : ℝ} {J : ℕ} {x : Rows r (J + 1)} {j : Fin (r + 1)} (h : x.2 0 = ofLp (Δ.v j)) : fault Δ t u x = ‖Δ.push t j (exit u x)‖ ^ 2 := by
  rw [fault, h]
  simp_rw [bump_v]
  simp

/-- How far the first shift is from the vertices. -/
def stray {J : ℕ} (x : Rows r (J + 1)) : ℝ := min 1 (∏ l, ‖toLp 2 (x.2 0) - Δ.v l‖)

theorem stray_cont {J : ℕ} : Continuous (stray Δ (J := J)) := by
  refine continuous_const.min (continuous_finsetProd _ fun l _ => ?_)
  exact (((PiLp.continuous_toLp 2 _).comp ((continuous_apply 0).comp continuous_snd)).sub continuous_const).norm
theorem stray_nonneg {J : ℕ} (x : Rows r (J + 1)) : 0 ≤ stray Δ x := le_min zero_le_one (Finset.prod_nonneg fun _ _ => norm_nonneg _)
theorem stray_zero {J : ℕ} {x : Rows r (J + 1)} : stray Δ x = 0 ↔ ∃ l, x.2 0 = ofLp (Δ.v l) := by
  have h1 : stray Δ x = 0 ↔ ∏ l, ‖toLp 2 (x.2 0) - Δ.v l‖ = 0 := by
    rw [stray]
    constructor
    · intro h
      rcases min_choice 1 (∏ l, ‖toLp 2 (x.2 0) - Δ.v l‖) with h2 | h2
      · rw [h2] at h; exact absurd h one_ne_zero
      · rwa [h2] at h
    · intro h; rw [h, min_eq_right zero_le_one]
  rw [h1, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨l, _, h⟩
    exact ⟨l, by rw [← sub_eq_zero.mp (norm_eq_zero.mp h)]⟩
  · rintro ⟨l, h⟩
    exact ⟨l, Finset.mem_univ _, by rw [h, toLp_ofLp, sub_self, norm_zero]⟩

/-- The distance of the output to the cone of its label, at most one, as a continuous function. -/
def haze (t u : ℝ) {J : ℕ} (x : Rows r (J + 1)) : ℝ := min 1 (∑ l, bump Δ l (x.2 0) * ‖Δ.push t l (exit u x)‖)

theorem haze_cont (t u : ℝ) {J : ℕ} : Continuous (haze Δ t u (J := J)) := by
  refine continuous_const.min (continuous_finsetSum _ fun l _ => ?_)
  exact ((bump_cont Δ l).comp ((continuous_apply 0).comp continuous_snd)).mul ((Δ.push_cont (t := t) (l := l)).comp (exit_cont u)).norm

theorem haze_nonneg (t u : ℝ) {J : ℕ} (x : Rows r (J + 1)) : 0 ≤ haze Δ t u x :=
  le_min zero_le_one (Finset.sum_nonneg fun l _ => mul_nonneg (bump_nonneg Δ l _) (norm_nonneg _))

theorem haze_v {t u : ℝ} {J : ℕ} {x : Rows r (J + 1)} {j : Fin (r + 1)} (h : x.2 0 = ofLp (Δ.v j)) : haze Δ t u x = min 1 ‖Δ.push t j (exit u x)‖ := by
  rw [haze, h]
  simp_rw [bump_v]
  simp

/-- The finite conditions on a law of rows, with error `τ`. -/
structure Draft (e K τ : ℝ) (J : ℕ) (S : ℕ → Mt r) (κ : Measure (Rows r (J + 1))) : Prop where
  prob : IsProbabilityMeasure κ
  sched : Schedule (J + 1) S
  first : S 1 = 0
  int : ∀ f : Rows r (J + 1) → ℝ, Measurable f → Integrable f κ
  bound : ∫ x, ‖x‖ ^ 2 ∂κ ≤ K
  test : ∀ (j : Fin (J + 1)) (s a : Fin (J + 1) → Fin r → ℝ) (v : Fin r → ℝ) (θ : ℝ),
    θ = 0 ∨ θ = -(Real.pi / 2) → ∑ i, s i ⬝ᵥ s i + v ⬝ᵥ v ≤ τ⁻¹ → ∑ i, a i ⬝ᵥ a i ≤ τ⁻¹ / 2 →
    |∫ x, Real.cos (θ + (probe j s a x + x.1 j ⬝ᵥ v)) ∂κ -
      Real.exp (-(v ⬝ᵥ (S (j + 1) - S j) *ᵥ v) / 2) * ∫ x, Real.cos (θ + probe j s a x) ∂κ| ≤ τ
  late : ∀ i < J + 1, ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂κ ≤
    a ⬝ᵥ (1 - S (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)
  vertex : ∫ x, stray Δ x ∂κ = 0
  law : ∀ l, |∫ x, bump Δ l (x.2 0) ∂κ - ((r:ℝ) + 1)⁻¹| ≤ τ

/-- The finite conditions with a small loss. -/
structure Nearly (t u e K τ : ℝ) (J : ℕ) (S : ℕ → Mt r) (κ : Measure (Rows r (J + 1))) : Prop extends Draft Δ e K τ J S κ where
  on : ∫ x, fault Δ t u x ∂κ ≤ τ

/-- **Limits of laws of rows with small errors.** -/
theorem draft_limit {e K : ℝ} {J : ℕ} {τ : ℕ → ℝ} (hτ0 : ∀ k, 0 < τ k) (hτ1 : ∀ k : ℕ, τ k ≤ 1 / ((k:ℝ) + 1)) {S : ℕ → ℕ → Mt r}
    {κ : ℕ → Measure (Rows r (J + 1))} (hN : ∀ k, Draft Δ e K (τ k) J (S k) (κ k)) :
    ∃ (l : Ultrafilter ℕ) (T : ℕ → Mt r) (ρ : Measure (Rows r (J + 1))), Tendsto τ l (𝓝 0) ∧ Loosely Δ e J T ρ ∧ (∀ᵐ x ∂ρ, ∃ j, x.2 0 = ofLp (Δ.v j)) ∧
      ∀ f : Rows r (J + 1) → ℝ, Continuous f → (∀ x, 0 ≤ f x) → ∀ B, (∀ᶠ k in (l : Filter ℕ), ∫ x, f x ∂(κ k) ≤ B) → Integrable f ρ ∧ ∫ x, f x ∂ρ ≤ B := by
  let l : Ultrafilter ℕ := hyperfilter ℕ
  have hl : (l : Filter ℕ) ≤ atTop := by rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hτl : Tendsto τ l (𝓝 0) := (squeeze_zero (fun k => (hτ0 k).le) hτ1 tendsto_one_div_add_atTop_nhds_zero_nat).mono_left hl
  have hτi : Tendsto (fun k => (τ k)⁻¹) l atTop :=
    tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨hτl, Eventually.of_forall fun k => hτ0 k⟩)
  obtain ⟨T, hT, hST⟩ := Access.schedule_limit l fun k => (hN k).sched
  have hκP : ∀ k, IsProbabilityMeasure (κ k) := fun k => (hN k).prob
  let κ' : ℕ → ProbabilityMeasure (Rows r (J + 1)) := fun k => ⟨κ k, inferInstance⟩
  have hint {f : Rows r (J + 1) → ℝ} (hf : Continuous f) (k : ℕ) : Integrable f (κ' k : Measure _) := (hN k).int f hf.measurable
  obtain ⟨ρ, hρ⟩ := Access.limit_exists l (κ := κ') (R := K) (hint (by fun_prop)) fun k => (hN k).bound
  have hρ2 : MemLp (fun x => x) 2 (ρ : Measure (Rows r (J + 1))) := by
    have h := (Access.weak_le hρ (F := fun x => ‖x‖ ^ 2) (by fun_prop) (fun x => sq_nonneg _) (hint (by fun_prop))
      (Eventually.of_forall fun k => (hN k).bound)).1
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 h
  have hbd {f : Rows r (J + 1) → ℝ} (hf : Continuous f) (h1 : ∀ x, |f x| ≤ 1) :
      Tendsto (fun k => ∫ x, f x ∂(κ k)) l (𝓝 (∫ x, f x ∂(ρ : Measure _))) := by
    let F : Rows r (J + 1) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup f hf 1 h1
    exact ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hρ F
  have hcos {f : Rows r (J + 1) → ℝ} (hf : Continuous f) :
      Tendsto (fun k => ∫ x, Real.cos (f x) ∂(κ k)) l (𝓝 (∫ x, Real.cos (f x) ∂(ρ : Measure _))) :=
    hbd (Real.continuous_cos.comp hf) fun x => Real.abs_cos_le_one _
  have hquad (j : ℕ) (hj : j ≤ J + 1) (a b : Fin r → ℝ) : Tendsto (fun k => a ⬝ᵥ S k j *ᵥ b) l (𝓝 (a ⬝ᵥ T j *ᵥ b)) := by
    simp only [dotProduct, mulVec]
    exact tendsto_finsetSum _ fun i _ => (tendsto_finsetSum _ fun m _ => (hST j hj i m).mul_const _).const_mul _
  have hind (j : Fin (J + 1)) : (ρ : Measure (Rows r (J + 1))).map (fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j)) =
      ((ρ : Measure (Rows r (J + 1))).map fun x => (Access.cut j x.1, Access.cut (j + 1) x.2)).prod (gauss (T (j + 1) - T j)) := by
    refine Access.indep_of_tests (hT.mono j j.2) j fun s a v θ hθ => ?_
    have c1 : Continuous fun x : Rows r (J + 1) => θ + (probe j s a x + x.1 j ⬝ᵥ v) := by unfold dotProduct; fun_prop
    have c2 : Continuous fun x : Rows r (J + 1) => θ + probe j s a x := by fun_prop
    have c3 : Tendsto (fun k => Real.exp (-(v ⬝ᵥ (S k (j + 1) - S k j) *ᵥ v) / 2)) l (𝓝 (Real.exp (-(v ⬝ᵥ (T (j + 1) - T j) *ᵥ v) / 2))) := by
      simp only [sub_mulVec, dotProduct_sub]
      exact (Real.continuous_exp.tendsto _).comp ((((hquad (j + 1) (by omega) v v).sub (hquad j (by omega) v v)).neg).div_const 2)
    have h3 := (hcos c1).sub (c3.mul (hcos c2))
    have h4 : Tendsto (fun k => ∫ x, Real.cos (θ + (probe j s a x + x.1 j ⬝ᵥ v)) ∂(κ k) -
        Real.exp (-(v ⬝ᵥ (S k (j + 1) - S k j) *ᵥ v) / 2) * ∫ x, Real.cos (θ + probe j s a x) ∂(κ k)) l (𝓝 0) := by
      refine squeeze_zero_norm' ?_ hτl
      filter_upwards [hτi.eventually_ge_atTop (∑ i, s i ⬝ᵥ s i + v ⬝ᵥ v), hτi.eventually_ge_atTop (2 * ∑ i, a i ⬝ᵥ a i)] with k k1 k2
      exact (hN k).test j s a v θ hθ k1 (by linarith)
    exact sub_eq_zero.1 (tendsto_nhds_unique h3 h4)
  have hsup : ∀ᵐ x ∂(ρ : Measure (Rows r (J + 1))), ∃ j, x.2 0 = ofLp (Δ.v j) := by
    have h1 := Access.weak_le hρ (stray_cont Δ) (stray_nonneg Δ) (hint (stray_cont Δ)) (Eventually.of_forall fun k => (hN k).vertex.le)
    have h2 : ∫ x, stray Δ x ∂(ρ : Measure (Rows r (J + 1))) = 0 := le_antisymm h1.2 (integral_nonneg (stray_nonneg Δ))
    filter_upwards [(integral_eq_zero_iff_of_nonneg (stray_nonneg Δ) h1.1).mp h2] with x hx
    exact (stray_zero Δ).mp hx
  refine ⟨l, T, ρ, hτl, ⟨inferInstance, hT, ?_, hρ2, hind, fun i hi a => ?_, ?_⟩, hsup, fun f hf hf0 B hB => Access.weak_le hρ hf hf0 (hint hf) hB⟩
  · ext a b
    refine tendsto_nhds_unique (hST 1 (by omega) a b) ?_
    simp only [(hN _).first]
    exact tendsto_const_nhds
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have c1 : Continuous fun x : Rows r (J + 1) => (a ⬝ᵥ ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0) ^ 2 := by
      have hc : Continuous fun x : Rows r (J + 1) => ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0 := by
        refine continuous_finsetSum _ fun j _ => ?_
        split_ifs <;> fun_prop
      unfold dotProduct; fun_prop
    refine (Access.weak_le hρ c1 (fun x => sq_nonneg _) (hint c1) ?_).2
    have h1 : Tendsto (fun k => a ⬝ᵥ (1 - S k (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)) l (𝓝 (a ⬝ᵥ (1 - T (i + 1)) *ᵥ a + e * (a ⬝ᵥ a))) := by
      simp only [sub_mulVec, dotProduct_sub]
      exact (tendsto_const_nhds.sub (hquad (i + 1) hi a a)).add_const _
    filter_upwards [h1.eventually_le_const (lt_add_of_pos_right _ hε)] with k hk
    exact ((hN k).late i hi a).trans hk
  · refine Measure.ext_of_singleton fun j => ?_
    have c1 : Continuous fun x : Rows r (J + 1) => bump Δ j (x.2 0) := (bump_cont Δ j).comp ((continuous_apply 0).comp continuous_snd)
    have h1 := hbd c1 fun x => by rw [abs_of_nonneg (bump_nonneg Δ _ _)]; exact bump_le Δ _ _
    have h2 : Tendsto (fun k => ∫ x, bump Δ j (x.2 0) ∂(κ k)) l (𝓝 ((r:ℝ) + 1)⁻¹) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      exact squeeze_zero (fun k => norm_nonneg _) (fun k => (hN k).law j) hτl
    have h3 := tendsto_nhds_unique h1 h2
    have hs : MeasurableSet ((fun x : Rows r (J + 1) => name Δ (x.2 0)) ⁻¹' {j}) := first_name Δ J (measurableSet_singleton j)
    have h4 : ∫ x, bump Δ j (x.2 0) ∂(ρ : Measure (Rows r (J + 1))) = ∫ x, ((fun x : Rows r (J + 1) => name Δ (x.2 0)) ⁻¹' {j}).indicator (1 : Rows r (J + 1) → ℝ) x ∂(ρ : Measure (Rows r (J + 1))) := by
      refine integral_congr_ae ?_
      filter_upwards [hsup] with x hx
      obtain ⟨m, hm⟩ := hx
      rw [hm, bump_v]
      by_cases h : m = j
      · have h5 : x ∈ (fun x : Rows r (J + 1) => name Δ (x.2 0)) ⁻¹' {j} := by
          show name Δ (x.2 0) = j
          rw [hm, name_v, h]
        rw [if_pos h, indicator_of_mem h5]; rfl
      · have h5 : x ∉ (fun x : Rows r (J + 1) => name Δ (x.2 0)) ⁻¹' {j} := fun h6 => by
          have h7 : name Δ (x.2 0) = j := h6
          rw [hm, name_v] at h7; exact h h7
        rw [if_neg h, indicator_of_notMem h5]
    rw [h4, integral_indicator_one hs] at h3
    rw [Measure.map_apply (first_name Δ J) (measurableSet_singleton j), die_single, ← ofReal_measureReal, h3, ENNReal.ofReal_inv_of_pos (by positivity)]
    congr 1
    rw [ENNReal.ofReal_add (Nat.cast_nonneg r) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]

/-- **No small errors without a traced law.** -/
theorem no_chart {t u e : ℝ} {J : ℕ} (hno : ∀ (T : ℕ → Mt r) (ρ : Measure (Rows r (J + 1))), ¬ Traced Δ t u e J T ρ) (K : ℝ) :
    ∃ τ₀ > 0, ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ S κ, ¬ Nearly Δ t u e K τ J S κ := by
  by_contra hcon
  push Not at hcon
  have hτ : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  choose τ hτ0 hτ1 S κ hN using fun k : ℕ => hcon (1 / ((k:ℝ) + 1)) (hτ k)
  obtain ⟨l, T, ρ, hτl, h, hsup, hweak⟩ := draft_limit Δ hτ0 hτ1 fun k => (hN k).toDraft
  refine hno T ρ ⟨h.prob, h.sched, h.first, h.sq, h.indep, h.late, h.law, ?_⟩
  have h1 := fun ε (hε : 0 < ε) => hweak _ (fault_cont Δ t u) (fault_nonneg Δ t u) ε ((hτl.eventually_le_const hε).mono fun k hk => (hN k).on.trans hk)
  have h2 : ∫ x, fault Δ t u x ∂ρ = 0 :=
    le_antisymm (le_of_forall_pos_le_add fun ε hε => by rw [zero_add]; exact (h1 ε hε).2) (integral_nonneg (fault_nonneg Δ t u))
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fault_nonneg Δ t u) (h1 1 one_pos).1).mp h2, hsup] with x hx hx2
  obtain ⟨j, hj⟩ := hx2
  have h3 : fault Δ t u x = 0 := hx
  rw [fault_v Δ hj] at h3
  have h4 : Δ.push t j (exit u x) = 0 := norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp h3)
  have h5 := Δ.near_mem (t := t) (l := j) (exit u x)
  rw [Simplex.near, h4, add_zero] at h5
  rw [hj, name_v]; exact h5

/-- **Laws of rows with small errors have a loss**, when their limits have. -/
theorem no_draft {t u e ε : ℝ} {J : ℕ} (hno : ∀ (T : ℕ → Mt r) (ρ : Measure (Rows r (J + 1))), Loosely Δ e J T ρ →
    ε < ∫ x, min 1 ‖Δ.push t (name Δ (x.2 0)) (exit u x)‖ ∂ρ) (K : ℝ) :
    ∃ τ₀ > 0, ∀ τ, 0 < τ → τ ≤ τ₀ → ∀ S κ, Draft Δ e K τ J S κ → ε < ∫ x, haze Δ t u x ∂κ := by
  by_contra hcon
  push Not at hcon
  have hτ : ∀ k : ℕ, (0:ℝ) < 1 / ((k:ℝ) + 1) := fun k => by positivity
  choose τ hτ0 hτ1 S κ hN hle using fun k : ℕ => hcon (1 / ((k:ℝ) + 1)) (hτ k)
  obtain ⟨l, T, ρ, hτl, h, hsup, hweak⟩ := draft_limit Δ hτ0 hτ1 hN
  refine (hno T ρ h).not_ge ?_
  refine le_trans (le_of_eq (integral_congr_ae ?_)) (hweak _ (haze_cont Δ t u) (haze_nonneg Δ t u) ε (Eventually.of_forall hle)).2
  filter_upwards [hsup] with x hx
  obtain ⟨j, hj⟩ := hx
  rw [haze_v Δ hj, hj, name_v]
end Multi
#print axioms Multi.no_chart
#print axioms Multi.no_draft
