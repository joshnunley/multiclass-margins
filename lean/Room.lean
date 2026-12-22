import Trim
import Unroll
import Refute
/-! Every law of labelled outputs is a fixed distance away from the cones, below the restricted threshold. The bound does not
depend on the number of steps, and it uses only a bounded function of the output. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology ENNReal unitInterval
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Input inputs before Schedule Delayed gauss)
variable {r J : ℕ} (Δ : Simplex r) {S : ℕ → Mt r}

/-- The coordinate of a prediction in one direction. -/
theorem dot_condExp {Ω : Type*} {m m0 : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Fin r → ℝ} (hD : MemLp D 2 P) (a : Fin r → ℝ) :
    ∫ x, (a ⬝ᵥ (D x - (P[D | m]) x)) ^ 2 ∂P = rms P (rest m P fun x => a ⬝ᵥ D x) ^ 2 := by
  let L : (Fin r → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    { toFun := fun x => a ⬝ᵥ x
      map_add' := fun x y => dotProduct_add a x y
      map_smul' := fun c x => dotProduct_smul c a x }
  have h1 := L.comp_condExp_comm (m := m) (hD.integrable (by norm_num))
  rw [rms_sq]
  refine integral_congr_ae ?_
  filter_upwards [h1] with x hx
  have h2 : a ⬝ᵥ (P[D | m]) x = (P[fun x => a ⬝ᵥ D x | m]) x := hx
  simp only [rest]
  rw [dotProduct_sub, h2]

/-- The Gaussian mass far out is small. -/
theorem far_small (r : ℕ) {w : ℝ} (hw : 0 < w) : ∃ N : ℕ, ∫ x, max 0 (x ⬝ᵥ x - N) ∂(gauss (1 : Mt r)) ≤ w := by
  have hi : Integrable (fun x : Fin r → ℝ => x ⬝ᵥ x) (gauss (1 : Mt r)) := len_int (Access.gauss_memLp 1)
  have hm : Measurable fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
  have h : Tendsto (fun N : ℕ => ∫ x, max 0 (x ⬝ᵥ x - N) ∂(gauss (1 : Mt r))) atTop (𝓝 (∫ _, (0:ℝ) ∂(gauss (1 : Mt r)))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => x ⬝ᵥ x) (fun N => (measurable_const.max (hm.sub measurable_const)).aestronglyMeasurable) hi
      (fun N => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (le_max_left _ _)]
      exact max_le (dot_pos x) (by linarith [Nat.cast_nonneg (α := ℝ) N])
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (x ⬝ᵥ x)] with N hN
      exact (max_eq_left (by linarith)).symm
  rw [integral_zero] at h
  exact (h.eventually (eventually_le_nhds hw)).exists

theorem tint_pair {F : Type*} [MeasurableSpace F] {f : Fin (r + 1) → Ev r → F} (h : ∀ l, Measurable (f l)) :
    Measurable fun q : unitInterval × Ev r => f (tint q.1) q.2 := by
  have h1 : Measurable fun p : Fin (r + 1) × Ev r => f p.1 p.2 := measurable_from_prod_countable_right h
  exact h1.comp ((tint_meas.comp measurable_fst).prodMk measurable_snd)

theorem tint_on {F : Type*} [MeasurableSpace F] {f : Fin (r + 1) → Ev r → F} (h : ∀ l, Measurable (f l)) {y : Input r J → Ev r} (hy : Measurable y) :
    Measurable fun p : Input r J => f (tint p.1) (y p) := (tint_pair h).comp (measurable_fst.prodMk hy)

theorem steer_yield (t : ℝ) {y : Input r J → Ev r} (hy : Measurable y) : Measurable fun p : Input r J => Δ.push t (tint p.1) (y p) :=
  tint_on (f := fun l z => Δ.push t l z) (fun _ => Δ.push_cont.measurable) hy

/-- The output of a displacement. -/
def yield (u : ℝ) (D : Input r J → Fin r → ℝ) (p : Input r J) : Ev r := toLp 2 (∑ j, p.2 j + u • D p)

theorem yield_meas (u : ℝ) {D : Input r J → Fin r → ℝ} (hD : Measurable D) : Measurable (yield u D) :=
  toLp_meas.comp (Measurable.add (by fun_prop) (hD.const_smul u))

theorem len_norm (x : Fin r → ℝ) : ‖(toLp 2 x : Ev r)‖ ^ 2 = x ⬝ᵥ x := Access.Exposure.norm_toLp_sq x

theorem delayed_len {D : Input r J → Fin r → ℝ} (hD : Delayed J S 1 D) : ∫ p, D p ⬝ᵥ D p ∂(inputs J S) ≤ r := by
  have h1 := Access.integral_len_le hD.sq (B := 0) PosSemidef.zero (e := 0) fun a => by simpa using hD.total a
  simpa using h1

theorem sq_grow {q e A R Q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ e / 8) (hq2 : q ≤ 1 / 2) (hR0 : 0 ≤ R) (hRA : R ≤ A) (hQ : R ^ 2 ≤ Q) :
    (R + 2 * q * A) ^ 2 ≤ Q + e * A ^ 2 := by
  have hA0 : 0 ≤ A := hR0.trans hRA
  have h8 : 4 * q + 4 * q ^ 2 ≤ e := by nlinarith
  have h9 := mul_le_mul_of_nonneg_right h8 (sq_nonneg A)
  have h10 : q * A * R ≤ q * A * A := mul_le_mul_of_nonneg_left hRA (by positivity)
  nlinarith

/-- The correction of a cut displacement. -/
def mend (t u M : ℝ) (D : Input r J → Fin r → ℝ) (p : Input r J) : Fin r → ℝ := ofLp (Δ.push t (tint p.1) (yield u (trim M D) p))

theorem mend_meas (t u M : ℝ) {D : Input r J → Fin r → ℝ} (hD : Measurable D) : Measurable (mend Δ t u M D) := by
  have h1 := steer_yield Δ t (yield_meas u (trim_meas hD M))
  exact (PiLp.continuous_ofLp 2 _).measurable.comp h1

/-- **The correction is small** when the output is near the cones, for cuts between two levels. -/
theorem mend_small (t : ℝ) {u q : ℝ} (hu : 0 < u) (hq0 : 0 < q) : ∃ L : ℝ, 1 ≤ L ∧ ∀ M' : ℝ, ∃ ε > 0, ∀ (J : ℕ) (S : ℕ → Mt r) (D : Input r J → Fin r → ℝ), Schedule J S → Delayed J S 1 D →
    ∫ p, min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ ∂(inputs J S) ≤ ε → ∀ M, L ≤ M → M ≤ M' →
      Integrable (fun p => mend Δ t u M D p ⬝ᵥ mend Δ t u M D p) (inputs J S) ∧ ∫ p, mend Δ t u M D p ⬝ᵥ mend Δ t u M D p ∂(inputs J S) ≤ (u * q) ^ 2 := by
  have hw : 0 < (u * q) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := far_small r (w := (u * q) ^ 2 / 6) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * N + 2 * t ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + 3 * r * c / (u * q) ^ 2 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨L, hL1, fun M' => ?_⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = 1 + (2 * N + 2 * (u * M' + |t|) ^ 2) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  refine ⟨(u * q) ^ 2 / (3 * c'), by positivity, fun J S D hS hD hcon M hM1 hM2 => ?_⟩
  have hDr : ∫ p, D p ⬝ᵥ D p ∂(inputs J S) ≤ r := delayed_len hD
  have hM0 : 0 < M := by linarith
  let s : Input r J → Fin r → ℝ := trim M D
  let y : Input r J → Ev r := yield u s
  let b : Input r J → Fin r → ℝ := mend Δ t u M D
  have mb : Measurable b := mend_meas Δ t u M hD.meas
  have hG : Measurable fun p : Input r J => ∑ j, p.2 j := by fun_prop
  have hGm : MemLp (fun p : Input r J => ∑ j, p.2 j) 2 (inputs J S) := by
    have h1 := Access.gauss_memLp (1 : Mt r)
    rw [← Access.sum_inputs hS] at h1
    exact h1.comp_of_map hG.aemeasurable
  -- the size of the correction
  have hpt (p : Input r J) : b p ⬝ᵥ b p ≤ c' * min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ + c / L * (D p ⬝ᵥ D p) + 2 * max 0 ((∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j) - N) := by
    set g : Ev r := toLp 2 (∑ j, p.2 j) with hg
    have hg2 : ‖g‖ ^ 2 = (∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j) := len_norm _
    rw [← hg2]
    have k0 : b p ⬝ᵥ b p = ‖Δ.push t (tint p.1) (y p)‖ ^ 2 := (len_norm (b p)).symm
    rw [k0]
    have k1 : 0 ≤ min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ := le_min zero_le_one (norm_nonneg _)
    have k2 : 0 ≤ c / L * (D p ⬝ᵥ D p) := mul_nonneg (by positivity) (dot_pos _)
    have k3 : ‖g‖ ^ 2 ≤ N + max 0 (‖g‖ ^ 2 - N) := by linarith [le_max_right 0 (‖g‖ ^ 2 - N)]
    have k4 := le_max_left 0 (‖g‖ ^ 2 - N)
    have k5 (z : Ev r) {B : ℝ} (hz : ‖z‖ ≤ ‖g‖ + B) (hB : 0 ≤ B) : ‖Δ.push t (tint p.1) z‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 * (B + |t|) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ((push_size Δ t (tint p.1) z).trans (add_le_add hz le_rfl)) 2
      nlinarith [sq_nonneg (‖g‖ - (B + |t|))]
    by_cases h1 : D p ⬝ᵥ D p ≤ M ^ 2
    · have e1 : y p = yield u D p := by simp only [y, yield, s, trim, if_pos h1]
      rw [e1]
      rcases le_or_gt ‖Δ.push t (tint p.1) (yield u D p)‖ 1 with h2 | h2
      · rw [min_eq_right h2] at k1 ⊢
        have h3 : ‖Δ.push t (tint p.1) (yield u D p)‖ ^ 2 ≤ 1 * ‖Δ.push t (tint p.1) (yield u D p)‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right h2 k1
        have h4 : 1 * ‖Δ.push t (tint p.1) (yield u D p)‖ ≤ c' * ‖Δ.push t (tint p.1) (yield u D p)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ k1
          rw [hc']; exact le_add_of_nonneg_right (by positivity)
        linarith
      · rw [min_eq_left h2.le]
        have h3 : ‖yield u D p‖ ≤ ‖g‖ + u * M' := by
          have e2 : yield u D p = g + u • toLp 2 (D p) := rfl
          rw [e2]
          refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
          rw [norm_smul, Real.norm_of_nonneg hu.le]
          refine mul_le_mul_of_nonneg_left (le_trans ?_ hM2) hu.le
          exact (abs_le_of_sq_le_sq (by rw [len_norm]; exact h1) hM0.le).trans' (le_abs_self _)
        have h4 := k5 _ h3 (mul_nonneg hu.le (hM0.le.trans hM2))
        rw [hc']; linarith
    · have e1 : y p = g := by simp only [y, yield, s, trim, if_neg h1, smul_zero, add_zero]; rfl
      rw [e1]
      have h2 := k5 g (B := 0) (by simp) le_rfl
      rw [zero_add, sq_abs] at h2
      have h3 : L ≤ D p ⬝ᵥ D p := by nlinarith [not_le.1 h1]
      have h4 : c ≤ c / L * (D p ⬝ᵥ D p) := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        exact mul_le_mul_of_nonneg_left h3 hc0
      have h5 := mul_nonneg hc'0.le k1
      rw [hc] at h4 ⊢; linarith
  have iφ : Integrable (fun p => min 1 ‖Δ.push t (tint p.1) (yield u D p)‖) (inputs J S) := by
    have h1 : Measurable fun p => min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ :=
      measurable_const.min (steer_yield Δ t (yield_meas u hD.meas)).norm
    refine (integrable_const (1:ℝ)).mono' h1.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]; exact min_le_left _ _
  have hmN : Measurable fun x : Fin r → ℝ => max 0 (x ⬝ᵥ x - (N:ℝ)) := by
    have : Measurable fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
    exact measurable_const.max (this.sub measurable_const)
  have iN : Integrable (fun p : Input r J => max 0 ((∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j) - (N:ℝ))) (inputs J S) := by
    refine (len_int hGm).mono' (hmN.comp hG).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (dot_pos _) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have tN : ∫ p : Input r J, max 0 ((∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j) - (N:ℝ)) ∂(inputs J S) ≤ (u * q) ^ 2 / 6 := by
    rw [← Access.sum_inputs hS, integral_map hG.aemeasurable hmN.aestronglyMeasurable] at hN
    exact hN
  have iR : Integrable (fun p : Input r J => c' * min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ + c / L * (D p ⬝ᵥ D p) + 2 * max 0 ((∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j) - (N:ℝ))) (inputs J S) :=
    ((iφ.const_mul _).add ((len_int hD.sq).const_mul _)).add (iN.const_mul 2)
  have mbb : Measurable fun p => b p ⬝ᵥ b p := by unfold dotProduct; fun_prop
  have ibb : Integrable (fun p => b p ⬝ᵥ b p) (inputs J S) :=
    iR.mono' mbb.aestronglyMeasurable (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (dot_pos _)]; exact hpt p)
  refine ⟨ibb, ?_⟩
  · refine (integral_mono ibb iR hpt).trans ?_
    have h1 := integral_add (μ := inputs J S) (f := fun p => c' * min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ + c / L * (D p ⬝ᵥ D p))
      (g := fun p => 2 * max 0 ((∑ j, p.2 j) ⬝ᵥ (∑ j, p.2 j) - (N:ℝ))) ((iφ.const_mul _).add ((len_int hD.sq).const_mul _)) (iN.const_mul 2)
    have h2 := integral_add (μ := inputs J S) (f := fun p => c' * min 1 ‖Δ.push t (tint p.1) (yield u D p)‖) (g := fun p => c / L * (D p ⬝ᵥ D p)) (iφ.const_mul _) ((len_int hD.sq).const_mul _)
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul]
    have h3 : c' * ∫ p, min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ ∂(inputs J S) ≤ (u * q) ^ 2 / 3 :=
      (mul_le_mul_of_nonneg_left hcon hc'0.le).trans (le_of_eq (by field_simp))
    have h4 : c / L * ∫ p, D p ⬝ᵥ D p ∂(inputs J S) ≤ (u * q) ^ 2 / 3 := by
      refine (mul_le_mul_of_nonneg_left hDr (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), hL]
      have h5 : (u * q) ^ 2 / 3 * (1 + 3 * r * c / (u * q) ^ 2) = (u * q) ^ 2 / 3 + c * r := by field_simp
      rw [h5]; linarith
    linarith

/-- **A cut and corrected displacement gives a traced law.** -/
theorem mend_traced (hS : Schedule J S) {D : Input r J → Fin r → ℝ} (hD : Delayed J S 1 D) {t u q e M : ℝ} (hu : 0 < u) (hq0 : 0 < q) (hq1 : q ≤ e / 8) (hq2 : q ≤ 1 / 2)
    (hM3 : ∀ m ≤ (inferInstance : MeasurableSpace (Input r J)), ∀ a : Fin r → ℝ,
      rms (inputs J S) (rest m (inputs J S) fun x => a ⬝ᵥ trim M D x) ≤ rms (inputs J S) (rest m (inputs J S) fun x => a ⬝ᵥ D x) + q * √(a ⬝ᵥ a))
    (ibb : Integrable (fun p => mend Δ t u M D p ⬝ᵥ mend Δ t u M D p) (inputs J S)) (hb : ∫ p, mend Δ t u M D p ⬝ᵥ mend Δ t u M D p ∂(inputs J S) ≤ (u * q) ^ 2) :
    ∃ T ρ, Traced Δ t u e (J + 1) T ρ := by
  have he : 0 ≤ e := by linarith
  let s : Input r J → Fin r → ℝ := trim M D
  let y : Input r J → Ev r := yield u s
  let b : Input r J → Fin r → ℝ := mend Δ t u M D
  have ms : Measurable s := trim_meas hD.meas M
  have ls : MemLp s 2 (inputs J S) := trim_memLp hD.meas hD.sq M
  have mb : Measurable b := mend_meas Δ t u M hD.meas
  have lb : MemLp b 2 (inputs J S) := by
    refine memLp_pi_iff.2 fun i => ?_
    have h1 : AEStronglyMeasurable (fun p => b p i) (inputs J S) := ((measurable_pi_apply i).comp mb).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq h1).2 (ibb.mono' ((measurable_pi_apply i).comp mb |>.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact Finset.single_le_sum (f := fun i => b p i * b p i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  -- the corrected displacement
  let E (p : Input r J) : Fin r → ℝ := s p + u⁻¹ • b p
  have mE : Measurable E := ms.add (mb.const_smul u⁻¹)
  have lE : MemLp E 2 (inputs J S) := ls.add (lb.const_smul u⁻¹)
  have hbr (a : Fin r → ℝ) : rms (inputs J S) (fun p => a ⬝ᵥ (u⁻¹ • b p)) ≤ q * √(a ⬝ᵥ a) := by
    refine rms_le (by positivity) ?_
    calc ∫ p, (a ⬝ᵥ (u⁻¹ • b p)) ^ 2 ∂(inputs J S) ≤ ∫ p, (a ⬝ᵥ a) * u⁻¹ ^ 2 * (b p ⬝ᵥ b p) ∂(inputs J S) := by
          refine integral_mono (dot_memLp (lb.const_smul u⁻¹) a).integrable_sq (ibb.const_mul _) fun p => ?_
          have h1 := mul_le_mul_of_nonneg_left (dot_sq_le a (b p)) (sq_nonneg u⁻¹)
          simp only [dotProduct_smul, smul_eq_mul]
          rw [mul_pow]; linarith
      _ ≤ (a ⬝ᵥ a) * u⁻¹ ^ 2 * (u * q) ^ 2 := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb (mul_nonneg (dot_pos a) (sq_nonneg _))
      _ = (q * √(a ⬝ᵥ a)) ^ 2 := by rw [mul_pow q, Real.sq_sqrt (dot_pos a)]; field_simp
  have eE (a : Fin r → ℝ) : (fun p => a ⬝ᵥ E p) = fun p => a ⬝ᵥ s p + a ⬝ᵥ (u⁻¹ • b p) := by funext p; exact dotProduct_add _ _ _
  refine ⟨_, _, unroll_traced Δ hS mE lE he (fun a => ?_) (fun j hj a => ?_) fun p => ?_⟩
  · have h1 := rms_add (dot_memLp ls a) (dot_memLp (lb.const_smul u⁻¹) a)
    have h2 : rms (inputs J S) (fun p => a ⬝ᵥ s p) ≤ √(a ⬝ᵥ a) := by
      refine (rms_mono (fun p => trim_sq M a p) (dot_memLp hD.sq a)).trans (Real.sqrt_le_sqrt ?_)
      simpa using hD.total a
    rw [← rms_sq, eE]
    have h3 : rms (inputs J S) (fun p => a ⬝ᵥ s p + a ⬝ᵥ (u⁻¹ • b p)) ≤ (1 + q) * √(a ⬝ᵥ a) := h1.trans ((add_le_add h2 (hbr a)).trans (le_of_eq (by ring)))
    refine (pow_le_pow_left₀ (rms_nonneg _ _) h3 2).trans ?_
    rw [mul_pow, Real.sq_sqrt (dot_pos a)]
    have h4 : (1 + q) ^ 2 ≤ 1 + e := by nlinarith
    have h5 := mul_le_mul_of_nonneg_right h4 (dot_pos a)
    linarith
  · have hm := Access.before_le r J j
    rw [dot_condExp lE, eE]
    have h1 := rest_add hm (dot_memLp ls a) (dot_memLp (lb.const_smul u⁻¹) a)
    have h2 := hM3 (before r J j) hm a
    have h3 := hD.delay j hj a
    rw [dot_condExp hD.sq] at h3
    have hSj : (S (j + 1)).PosSemidef := by
      have h4 : ∀ i ≤ J, (S i).PosSemidef := by
        intro i hi
        induction i with
        | zero => rw [hS.zero]; exact PosSemidef.zero
        | succ i ih =>
          have h5 := (ih (by omega)).add (hS.mono i (by omega))
          rwa [add_sub_cancel] at h5
      exact h4 _ hj
    have h6 : a ⬝ᵥ (1 - S (j + 1)) *ᵥ a ≤ a ⬝ᵥ a := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub]
      have := hSj.dotProduct_mulVec_nonneg a
      simp only [star_trivial] at this
      linarith
    set Q := a ⬝ᵥ (1 - S (j + 1)) *ᵥ a with hQ
    set R := rms (inputs J S) (rest (before r J j) (inputs J S) fun p => a ⬝ᵥ D p) with hR
    have hR0 : 0 ≤ R := rms_nonneg _ _
    set A := √(a ⬝ᵥ a) with hA
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = a ⬝ᵥ a := Real.sq_sqrt (dot_pos a)
    have hRA : R ≤ A := (Real.le_sqrt hR0 (dot_pos a)).2 (h3.trans h6)
    have h7 : rms (inputs J S) (rest (before r J j) (inputs J S) fun p => a ⬝ᵥ s p + a ⬝ᵥ (u⁻¹ • b p)) ≤ R + 2 * q * A :=
      h1.trans ((add_le_add h2 (hbr a)).trans (le_of_eq (by ring)))
    refine (pow_le_pow_left₀ (rms_nonneg _ _) h7 2).trans ?_
    rw [← hA2]
    exact sq_grow hq0.le hq1 hq2 hR0 hRA h3
  · have e1 : (toLp 2 (∑ j, p.2 j + u • E p) : Ev r) = Δ.near t (tint p.1) (y p) := by
      have e2 : u • E p = u • s p + b p := by simp only [E]; rw [smul_add, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
      rw [e2, ← add_assoc]; rfl
    rw [e1]; exact Δ.near_mem _

/-- **Outputs of delayed displacements stay away from the cones.** -/
theorem region_floor (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu : 0 < u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ ε > 0, ∀ (J : ℕ) (S : ℕ → Mt r) (D : Input r J → Fin r → ℝ), Schedule J S → Delayed J S 1 D →
      ε < ∫ p, min 1 ‖Δ.push t (tint p.1) (yield u D p)‖ ∂(inputs J S) := by
  obtain ⟨e, he, hno⟩ := slack_exists Δ hr Z hu.le hd
  obtain ⟨q, hq⟩ : ∃ q, q = min (e / 8) (1 / 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ e / 8 := by rw [hq]; exact min_le_left _ _
  have hq2 : q ≤ 1 / 2 := by rw [hq]; exact min_le_right _ _
  obtain ⟨L, hL, hL'⟩ := mend_small Δ t hu hq0
  obtain ⟨M', hM'⟩ := trim_exists r hq0 (lt_of_lt_of_le one_pos hL)
  obtain ⟨ε, hε, h⟩ := hL' M'
  refine ⟨ε, hε, fun J S D hS hD => ?_⟩
  by_contra hcon
  obtain ⟨M, hM1, hM2, hM3⟩ := hM' (Input r J) (inputs J S) D hD.meas hD.sq (delayed_len hD)
  obtain ⟨h1, h2⟩ := h J S D hS hD (not_lt.1 hcon) M hM1 hM2
  obtain ⟨T, ρ, hT⟩ := mend_traced Δ hS hD hu hq0 hq1 hq2 hM3 h1 h2
  exact hno (J + 1) T ρ (Nat.succ_pos J) hT
end Multi
#print axioms Multi.region_floor
