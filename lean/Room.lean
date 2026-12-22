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
open Access (Schedule Rows gauss)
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

section Feed
variable {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω}
  {l : Ω → Fin (r + 1)} {G : Fin J → Ω → Fin r → ℝ}

theorem push_label (t : ℝ) (hl : Measurable l) {y : Ω → Ev r} (hy : Measurable y) : Measurable fun p => Δ.push t (l p) (y p) := by
  have h1 (f : Fin (r + 1) → Ev r → Ev r) (h : ∀ i, Measurable (f i)) : Measurable fun p => f (l p) (y p) := by
    have h2 : Measurable fun p : Fin (r + 1) × Ev r => f p.1 p.2 := measurable_from_prod_countable_right h
    exact h2.comp (hl.prodMk hy)
  exact h1 (Δ.push t) fun i => Δ.push_cont.measurable

/-- The output of a displacement. -/
def yield (G : Fin J → Ω → Fin r → ℝ) (u : ℝ) (D : Ω → Fin r → ℝ) (p : Ω) : Ev r := toLp 2 (∑ j, G j p + u • D p)

theorem yield_meas (w : Feed J S P F l G) (u : ℝ) {D : Ω → Fin r → ℝ} (hD : Measurable D) : Measurable (yield G u D) :=
  toLp_meas.comp (w.sum_meas.add (hD.const_smul u))

theorem len_norm (x : Fin r → ℝ) : ‖(toLp 2 x : Ev r)‖ ^ 2 = x ⬝ᵥ x := Access.Exposure.norm_toLp_sq x

theorem slow_len {e : ℝ} (he : e ≤ 1) {D : Ω → Fin r → ℝ} (hD : Slow J S P F e D) : ∫ p, D p ⬝ᵥ D p ∂P ≤ 2 * r := by
  have h1 := Access.integral_len_le hD.sq (B := 0) PosSemidef.zero (e := e) fun a => by simpa using hD.total a
  have h2 : (r:ℝ) * (1 + e) ≤ r * 2 := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg r)
  linarith

theorem sq_grow {q e e₀ A R Q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ e / 16) (hq2 : q ≤ 1 / 2) (he0 : e₀ ≤ e / 2) (he1 : e₀ ≤ 1) (hA : 0 ≤ A)
    (hQA : Q ≤ A ^ 2) (hQ : R ^ 2 ≤ Q + e₀ * A ^ 2) : (R + 2 * q * A) ^ 2 ≤ Q + e * A ^ 2 := by
  have hA2 := sq_nonneg A
  have h1 : e₀ * A ^ 2 ≤ 1 * A ^ 2 := mul_le_mul_of_nonneg_right he1 hA2
  have hR : R ≤ 3 / 2 * A := le_of_abs_le (abs_le_of_sq_le_sq (by linarith [show (3 / 2 * A) ^ 2 = 9 / 4 * A ^ 2 by ring]) (by positivity))
  have h2 : q * A * R ≤ q * A * (3 / 2 * A) := mul_le_mul_of_nonneg_left hR (by positivity)
  have h3 : e₀ * A ^ 2 ≤ e / 2 * A ^ 2 := mul_le_mul_of_nonneg_right he0 hA2
  have h4 : q * A ^ 2 ≤ e / 16 * A ^ 2 := mul_le_mul_of_nonneg_right hq1 hA2
  have h5 : q * (q * A ^ 2) ≤ 1 / 2 * (q * A ^ 2) := mul_le_mul_of_nonneg_right hq2 (by positivity)
  linarith [show (R + 2 * q * A) ^ 2 = R ^ 2 + 4 * (q * A * R) + 4 * (q * (q * A ^ 2)) by ring, show q * A * (3 / 2 * A) = 3 / 2 * (q * A ^ 2) by ring]

/-- The correction of a cut displacement. -/
def mend (l : Ω → Fin (r + 1)) (G : Fin J → Ω → Fin r → ℝ) (t u M : ℝ) (D : Ω → Fin r → ℝ) (p : Ω) : Fin r → ℝ := ofLp (Δ.push t (l p) (yield G u (trim M D) p))

theorem mend_meas (w : Feed J S P F l G) (t u M : ℝ) {D : Ω → Fin r → ℝ} (hD : Measurable D) : Measurable (mend Δ l G t u M D) := by
  have h1 := push_label Δ t w.lab_meas (yield_meas w u (trim_meas hD M))
  exact (PiLp.continuous_ofLp 2 _).measurable.comp h1

/-- **The correction is small** when the output is near the cones, for cuts between two levels. -/
theorem mend_small (t : ℝ) {u q : ℝ} (hu : 0 < u) (hq0 : 0 < q) : ∃ L : ℝ, 1 ≤ L ∧ ∀ M' : ℝ, ∃ ε > 0, ∀ (J : ℕ) (S : ℕ → Mt r) (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : ℕ → MeasurableSpace Ω) (l : Ω → Fin (r + 1)) (G : Fin J → Ω → Fin r → ℝ) (e : ℝ) (D : Ω → Fin r → ℝ), Schedule J S → Feed J S P F l G → e ≤ 1 → Slow J S P F e D →
    ∫ p, min 1 ‖Δ.push t (l p) (yield G u D p)‖ ∂P ≤ ε → ∀ M, L ≤ M → M ≤ M' →
      Integrable (fun p => mend Δ l G t u M D p ⬝ᵥ mend Δ l G t u M D p) P ∧ ∫ p, mend Δ l G t u M D p ⬝ᵥ mend Δ l G t u M D p ∂P ≤ (u * q) ^ 2 := by
  have hw : 0 < (u * q) ^ 2 := by positivity
  obtain ⟨N, hN⟩ := far_small r (w := (u * q) ^ 2 / 6) (by positivity)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 2 * N + 2 * t ^ 2 := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc]; positivity
  obtain ⟨L, hL⟩ : ∃ L : ℝ, L = 1 + 6 * r * c / (u * q) ^ 2 := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by rw [hL]; exact le_add_of_nonneg_right (by positivity)
  refine ⟨L, hL1, fun M' => ?_⟩
  obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = 1 + (2 * N + 2 * (u * M' + |t|) ^ 2) := ⟨_, rfl⟩
  have hc'0 : 0 < c' := by rw [hc']; positivity
  refine ⟨(u * q) ^ 2 / (3 * c'), by positivity, fun J S Ω _ P _ F l G e D hS w he hD hcon M hM1 hM2 => ?_⟩
  have hDr : ∫ p, D p ⬝ᵥ D p ∂P ≤ 2 * r := slow_len he hD
  have hM0 : 0 < M := by linarith
  let s : Ω → Fin r → ℝ := trim M D
  let y : Ω → Ev r := yield G u s
  let b : Ω → Fin r → ℝ := mend Δ l G t u M D
  have mb : Measurable b := mend_meas Δ w t u M hD.meas
  have hG : Measurable fun p : Ω => ∑ j, G j p := w.sum_meas
  have hGm : MemLp (fun p : Ω => ∑ j, G j p) 2 P := w.sum_memLp
  -- the size of the correction
  have hpt (p : Ω) : b p ⬝ᵥ b p ≤ c' * min 1 ‖Δ.push t (l p) (yield G u D p)‖ + c / L * (D p ⬝ᵥ D p) + 2 * max 0 ((∑ j, G j p) ⬝ᵥ (∑ j, G j p) - N) := by
    set g : Ev r := toLp 2 (∑ j, G j p) with hg
    have hg2 : ‖g‖ ^ 2 = (∑ j, G j p) ⬝ᵥ (∑ j, G j p) := len_norm _
    rw [← hg2]
    have k0 : b p ⬝ᵥ b p = ‖Δ.push t (l p) (y p)‖ ^ 2 := (len_norm (b p)).symm
    rw [k0]
    have k1 : 0 ≤ min 1 ‖Δ.push t (l p) (yield G u D p)‖ := le_min zero_le_one (norm_nonneg _)
    have k2 : 0 ≤ c / L * (D p ⬝ᵥ D p) := mul_nonneg (by positivity) (dot_pos _)
    have k3 : ‖g‖ ^ 2 ≤ N + max 0 (‖g‖ ^ 2 - N) := by linarith [le_max_right 0 (‖g‖ ^ 2 - N)]
    have k4 := le_max_left 0 (‖g‖ ^ 2 - N)
    have k5 (z : Ev r) {B : ℝ} (hz : ‖z‖ ≤ ‖g‖ + B) (hB : 0 ≤ B) : ‖Δ.push t (l p) z‖ ^ 2 ≤ 2 * ‖g‖ ^ 2 + 2 * (B + |t|) ^ 2 := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) ((push_size Δ t (l p) z).trans (add_le_add hz le_rfl)) 2
      nlinarith [sq_nonneg (‖g‖ - (B + |t|))]
    by_cases h1 : D p ⬝ᵥ D p ≤ M ^ 2
    · have e1 : y p = yield G u D p := by simp only [y, yield, s, trim, if_pos h1]
      rw [e1]
      rcases le_or_gt ‖Δ.push t (l p) (yield G u D p)‖ 1 with h2 | h2
      · rw [min_eq_right h2] at k1 ⊢
        have h3 : ‖Δ.push t (l p) (yield G u D p)‖ ^ 2 ≤ 1 * ‖Δ.push t (l p) (yield G u D p)‖ := by rw [sq]; exact mul_le_mul_of_nonneg_right h2 k1
        have h4 : 1 * ‖Δ.push t (l p) (yield G u D p)‖ ≤ c' * ‖Δ.push t (l p) (yield G u D p)‖ := by
          refine mul_le_mul_of_nonneg_right ?_ k1
          rw [hc']; exact le_add_of_nonneg_right (by positivity)
        linarith
      · rw [min_eq_left h2.le]
        have h3 : ‖yield G u D p‖ ≤ ‖g‖ + u * M' := by
          have e2 : yield G u D p = g + u • toLp 2 (D p) := rfl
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
  have iφ : Integrable (fun p => min 1 ‖Δ.push t (l p) (yield G u D p)‖) P := by
    have h1 : Measurable fun p => min 1 ‖Δ.push t (l p) (yield G u D p)‖ :=
      measurable_const.min (push_label Δ t w.lab_meas (yield_meas w u hD.meas)).norm
    refine (integrable_const (1:ℝ)).mono' h1.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (le_min zero_le_one (norm_nonneg _))]; exact min_le_left _ _
  have hmN : Measurable fun x : Fin r → ℝ => max 0 (x ⬝ᵥ x - (N:ℝ)) := by
    have : Measurable fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop
    exact measurable_const.max (this.sub measurable_const)
  have iN : Integrable (fun p : Ω => max 0 ((∑ j, G j p) ⬝ᵥ (∑ j, G j p) - (N:ℝ))) P := by
    refine (len_int hGm).mono' (hmN.comp hG).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (le_max_left _ _)]
    exact max_le (dot_pos _) (by linarith [Nat.cast_nonneg (α := ℝ) N])
  have tN : ∫ p : Ω, max 0 ((∑ j, G j p) ⬝ᵥ (∑ j, G j p) - (N:ℝ)) ∂P ≤ (u * q) ^ 2 / 6 := by
    rw [← w.sum_law hS, integral_map hG.aemeasurable hmN.aestronglyMeasurable] at hN
    exact hN
  have iR : Integrable (fun p : Ω => c' * min 1 ‖Δ.push t (l p) (yield G u D p)‖ + c / L * (D p ⬝ᵥ D p) + 2 * max 0 ((∑ j, G j p) ⬝ᵥ (∑ j, G j p) - (N:ℝ))) P :=
    ((iφ.const_mul _).add ((len_int hD.sq).const_mul _)).add (iN.const_mul 2)
  have mbb : Measurable fun p => b p ⬝ᵥ b p := by unfold dotProduct; fun_prop
  have ibb : Integrable (fun p => b p ⬝ᵥ b p) P :=
    iR.mono' mbb.aestronglyMeasurable (Eventually.of_forall fun p => by rw [Real.norm_of_nonneg (dot_pos _)]; exact hpt p)
  refine ⟨ibb, ?_⟩
  · refine (integral_mono ibb iR hpt).trans ?_
    have h1 := integral_add (μ := P) (f := fun p => c' * min 1 ‖Δ.push t (l p) (yield G u D p)‖ + c / L * (D p ⬝ᵥ D p))
      (g := fun p => 2 * max 0 ((∑ j, G j p) ⬝ᵥ (∑ j, G j p) - (N:ℝ))) ((iφ.const_mul _).add ((len_int hD.sq).const_mul _)) (iN.const_mul 2)
    have h2 := integral_add (μ := P) (f := fun p => c' * min 1 ‖Δ.push t (l p) (yield G u D p)‖) (g := fun p => c / L * (D p ⬝ᵥ D p)) (iφ.const_mul _) ((len_int hD.sq).const_mul _)
    rw [h1, h2, integral_const_mul, integral_const_mul, integral_const_mul]
    have h3 : c' * ∫ p, min 1 ‖Δ.push t (l p) (yield G u D p)‖ ∂P ≤ (u * q) ^ 2 / 3 :=
      (mul_le_mul_of_nonneg_left hcon hc'0.le).trans (le_of_eq (by field_simp))
    have h4 : c / L * ∫ p, D p ⬝ᵥ D p ∂P ≤ (u * q) ^ 2 / 3 := by
      refine (mul_le_mul_of_nonneg_left hDr (by positivity)).trans ?_
      rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith), hL]
      have h5 : (u * q) ^ 2 / 3 * (1 + 6 * r * c / (u * q) ^ 2) = (u * q) ^ 2 / 3 + c * (2 * r) := by field_simp; ring
      rw [h5]; linarith
    linarith

/-- **A cut and corrected displacement gives a traced law.** -/
theorem mend_traced (hS : Schedule J S) (w : Feed J S P F l G) {D : Ω → Fin r → ℝ} {t u q e e₀ M : ℝ} (he0 : e₀ ≤ e / 2) (he1 : e₀ ≤ 1) (hD : Slow J S P F e₀ D)
    (hu : 0 < u) (hq0 : 0 < q) (hq1 : q ≤ e / 16) (hq2 : q ≤ 1 / 2)
    (hM3 : ∀ m ≤ m0, ∀ a : Fin r → ℝ,
      rms P (rest m P fun x => a ⬝ᵥ trim M D x) ≤ rms P (rest m P fun x => a ⬝ᵥ D x) + q * √(a ⬝ᵥ a))
    (ibb : Integrable (fun p => mend Δ l G t u M D p ⬝ᵥ mend Δ l G t u M D p) P) (hb : ∫ p, mend Δ l G t u M D p ⬝ᵥ mend Δ l G t u M D p ∂P ≤ (u * q) ^ 2) :
    ∃ T ρ, Traced Δ t u e (J + 1) T ρ := by
  have he : 0 ≤ e := by linarith
  let s : Ω → Fin r → ℝ := trim M D
  let y : Ω → Ev r := yield G u s
  let b : Ω → Fin r → ℝ := mend Δ l G t u M D
  have ms : Measurable s := trim_meas hD.meas M
  have ls : MemLp s 2 P := trim_memLp hD.meas hD.sq M
  have mb : Measurable b := mend_meas Δ w t u M hD.meas
  have lb : MemLp b 2 P := by
    refine memLp_pi_iff.2 fun i => ?_
    have h1 : AEStronglyMeasurable (fun p => b p i) P := ((measurable_pi_apply i).comp mb).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq h1).2 (ibb.mono' ((measurable_pi_apply i).comp mb |>.pow_const 2).aestronglyMeasurable (Eventually.of_forall fun p => ?_))
    rw [Real.norm_of_nonneg (sq_nonneg _), sq]
    exact Finset.single_le_sum (f := fun i => b p i * b p i) (fun i _ => mul_self_nonneg _) (Finset.mem_univ i)
  -- the corrected displacement
  let E (p : Ω) : Fin r → ℝ := s p + u⁻¹ • b p
  have mE : Measurable E := ms.add (mb.const_smul u⁻¹)
  have lE : MemLp E 2 P := ls.add (lb.const_smul u⁻¹)
  have hbr (a : Fin r → ℝ) : rms P (fun p => a ⬝ᵥ (u⁻¹ • b p)) ≤ q * √(a ⬝ᵥ a) := by
    refine rms_le (by positivity) ?_
    calc ∫ p, (a ⬝ᵥ (u⁻¹ • b p)) ^ 2 ∂P ≤ ∫ p, (a ⬝ᵥ a) * u⁻¹ ^ 2 * (b p ⬝ᵥ b p) ∂P := by
          refine integral_mono (dot_memLp (lb.const_smul u⁻¹) a).integrable_sq (ibb.const_mul _) fun p => ?_
          have h1 := mul_le_mul_of_nonneg_left (dot_sq_le a (b p)) (sq_nonneg u⁻¹)
          simp only [dotProduct_smul, smul_eq_mul]
          rw [mul_pow]; linarith
      _ ≤ (a ⬝ᵥ a) * u⁻¹ ^ 2 * (u * q) ^ 2 := by
          rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left hb (mul_nonneg (dot_pos a) (sq_nonneg _))
      _ = (q * √(a ⬝ᵥ a)) ^ 2 := by rw [mul_pow q, Real.sq_sqrt (dot_pos a)]; field_simp
  have eE (a : Fin r → ℝ) : (fun p => a ⬝ᵥ E p) = fun p => a ⬝ᵥ s p + a ⬝ᵥ (u⁻¹ • b p) := by funext p; exact dotProduct_add _ _ _
  refine ⟨_, _, unroll_traced Δ w hS he ⟨mE, lE, fun a => ?_, fun j hj a => ?_⟩ fun p => ?_⟩
  · have h1 := rms_add (dot_memLp ls a) (dot_memLp (lb.const_smul u⁻¹) a)
    have h2 : rms P (fun p => a ⬝ᵥ s p) ≤ rms P (fun p => a ⬝ᵥ D p) := rms_mono (fun p => trim_sq M a p) (dot_memLp hD.sq a)
    set R := rms P (fun p => a ⬝ᵥ D p) with hR
    have h3 : R ^ 2 ≤ a ⬝ᵥ a + e₀ * (a ⬝ᵥ a) := (rms_sq P _).trans_le (hD.total a)
    set A := √(a ⬝ᵥ a) with hA
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = a ⬝ᵥ a := Real.sq_sqrt (dot_pos a)
    rw [← rms_sq, eE]
    have h4 : rms P (fun p => a ⬝ᵥ s p + a ⬝ᵥ (u⁻¹ • b p)) ≤ R + 2 * q * A := by
      refine h1.trans ((add_le_add h2 (hbr a)).trans ?_)
      linarith [mul_nonneg hq0.le hA0]
    refine (pow_le_pow_left₀ (rms_nonneg _ _) h4 2).trans ?_
    rw [← hA2] at h3 ⊢
    exact sq_grow hq0.le hq1 hq2 he0 he1 hA0 le_rfl h3
  · have hm := w.le j
    rw [dot_condExp lE, eE]
    have h1 := rest_add hm (dot_memLp ls a) (dot_memLp (lb.const_smul u⁻¹) a)
    have h2 := hM3 (F j) hm a
    have h3 := hD.delay j hj a
    rw [dot_condExp hD.sq] at h3
    have hSj := sched_psd hS (j + 1) hj
    have h6 : a ⬝ᵥ (1 - S (j + 1)) *ᵥ a ≤ a ⬝ᵥ a := by
      rw [sub_mulVec, one_mulVec, dotProduct_sub]
      have := hSj.dotProduct_mulVec_nonneg a
      simp only [star_trivial] at this
      linarith
    set Q := a ⬝ᵥ (1 - S (j + 1)) *ᵥ a with hQ
    set R := rms P (rest (F j) P fun p => a ⬝ᵥ D p) with hR
    set A := √(a ⬝ᵥ a) with hA
    have hA0 : 0 ≤ A := Real.sqrt_nonneg _
    have hA2 : A ^ 2 = a ⬝ᵥ a := Real.sq_sqrt (dot_pos a)
    have h7 : rms P (rest (F j) P fun p => a ⬝ᵥ s p + a ⬝ᵥ (u⁻¹ • b p)) ≤ R + 2 * q * A :=
      h1.trans ((add_le_add h2 (hbr a)).trans (le_of_eq (by ring)))
    refine (pow_le_pow_left₀ (rms_nonneg _ _) h7 2).trans ?_
    rw [← hA2] at h3 h6 ⊢
    exact sq_grow hq0.le hq1 hq2 he0 he1 hA0 h6 h3
  · have e1 : (toLp 2 (∑ j, G j p + u • E p) : Ev r) = Δ.near t (l p) (y p) := by
      have e2 : u • E p = u • s p + b p := by simp only [E]; rw [smul_add, smul_smul, mul_inv_cancel₀ hu.ne', one_smul]
      rw [e2, ← add_assoc]; rfl
    rw [e1]; exact Δ.near_mem _

end Feed

/-! ### Laws of rows -/

/-- The laws of increments and shifts that stable procedures give, up to an error `e`. -/
structure Loosely (Δ : Simplex r) (e : ℝ) (J : ℕ) (T : ℕ → Mt r) (ρ : Measure (Rows r (J + 1))) : Prop where
  prob : IsProbabilityMeasure ρ
  sched : Schedule (J + 1) T
  first : T 1 = 0
  sq : MemLp (fun x => x) 2 ρ
  indep : ∀ j : Fin (J + 1), ρ.map (fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j)) =
    (ρ.map fun x => (Access.cut j x.1, Access.cut (j + 1) x.2)).prod (gauss (T (j + 1) - T j))
  late : ∀ i < J + 1, ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂ρ ≤
    a ⬝ᵥ (1 - T (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)
  law : ρ.map (fun x => name Δ (x.2 0)) = die r

/-- The output of a row. The first shift only carries the label. -/
def exit (u : ℝ) {J : ℕ} (x : Rows r (J + 1)) : Ev r := toLp 2 (∑ j, x.1 j + u • ∑ j : Fin (J + 1), if 0 < j.1 then x.2 j else 0)

/-- What a row shows before the increment `j`. -/
@[instance_reducible] def visible (r J j : ℕ) : MeasurableSpace (Rows r (J + 1)) :=
  MeasurableSpace.comap (fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2) : Rows r (J + 1))) inferInstance

theorem shown_meas (j : ℕ) : Measurable[visible r J j] fun x : Rows r (J + 1) => ((Access.cut j x.1, Access.cut (j + 1) x.2) : Rows r (J + 1)) :=
  comap_measurable _

theorem cut_cut {j k : ℕ} (h : j ≤ k) (x : Fin (J + 1) → Fin r → ℝ) : Access.cut j (Access.cut k x) = Access.cut j x := by
  funext i
  simp only [Access.cut]
  split_ifs with h1 h2
  · rfl
  · exact absurd (h1.trans_le h) h2
  · rfl

theorem shown_shift {i j : ℕ} (h : i ≤ j) (hi : i < J + 1) : Measurable[visible r J j] fun x : Rows r (J + 1) => x.2 ⟨i, hi⟩ := by
  have e : (fun x : Rows r (J + 1) => x.2 ⟨i, hi⟩) = (fun y : Rows r (J + 1) => y.2 ⟨i, hi⟩) ∘ fun x => (Access.cut j x.1, Access.cut (j + 1) x.2) := by
    funext x
    exact (if_pos (Nat.lt_succ_of_le h)).symm
  rw [e]
  exact ((measurable_pi_apply _).comp measurable_snd).comp (shown_meas j)

/-- A law of rows as information that grows. -/
theorem Loosely.feed {Δ : Simplex r} {e : ℝ} {T : ℕ → Mt r} {ρ : Measure (Rows r (J + 1))} (h : Loosely Δ e J T ρ) :
    Feed (J + 1) T ρ (visible r J) (fun x => name Δ (x.2 0)) fun j x => x.1 j := by
  have := h.prob
  have hc (j : ℕ) : Measurable fun x : Rows r (J + 1) => ((Access.cut j x.1, Access.cut (j + 1) x.2) : Rows r (J + 1)) := by fun_prop
  have hx (j : Fin (J + 1)) : Measurable fun x : Rows r (J + 1) => x.1 j := (measurable_pi_apply _).comp measurable_fst
  have hi (j : Fin (J + 1)) : ρ.map (fun x => x.1 j) = gauss (T (j + 1) - T j) := by
    have := Measure.isProbabilityMeasure_map (μ := ρ) (hc j).aemeasurable
    have h1 := congrArg (Measure.map Prod.snd) (h.indep j)
    rw [Measure.map_map measurable_snd ((hc j).prodMk (hx j)), Measure.map_snd_prod, measure_univ, one_smul] at h1
    exact h1
  refine ⟨fun j => (hc j).comap_le, fun i j hij => ?_, ?_, h.law, fun j => ?_, fun j => ?_, hi⟩
  · refine Measurable.comap_le ?_
    have e : (fun x : Rows r (J + 1) => ((Access.cut i x.1, Access.cut (i + 1) x.2) : Rows r (J + 1))) =
        (fun y : Rows r (J + 1) => ((Access.cut i y.1, Access.cut (i + 1) y.2) : Rows r (J + 1))) ∘ fun x => (Access.cut j x.1, Access.cut (j + 1) x.2) := by
      funext x
      simp only [Function.comp_apply]
      rw [cut_cut hij, cut_cut (Nat.succ_le_succ hij)]
    rw [e]
    exact (hc i).comp (shown_meas j)
  · exact (name_meas Δ).comp (shown_shift le_rfl (Nat.succ_pos J))
  · have e : (fun x : Rows r (J + 1) => x.1 j) = (fun y : Rows r (J + 1) => y.1 j) ∘ fun x => (Access.cut (j + 1) x.1, Access.cut (j + 1 + 1) x.2) := by
      funext x
      exact (if_pos (Nat.lt_succ_self _)).symm
    rw [e]
    exact (hx j).comp (shown_meas (j + 1))
  · have h1 := h.indep j
    rw [← hi j] at h1
    exact ((indepFun_iff_map_prod_eq_prod_map_map (hc j).aemeasurable (hx j).aemeasurable).2 h1).symm

/-- The later shifts of a row as a displacement. -/
theorem Loosely.slow {Δ : Simplex r} {e : ℝ} {T : ℕ → Mt r} {ρ : Measure (Rows r (J + 1))} (h : Loosely Δ e J T ρ) :
    Slow (J + 1) T ρ (visible r J) e fun x => ∑ j : Fin (J + 1), if 0 < j.1 then x.2 j else 0 := by
  have := h.prob
  have hm (i : ℕ) : Measurable fun x : Rows r (J + 1) => ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0 := by
    refine Finset.measurable_fun_sum _ fun j _ => ?_
    split_ifs
    · exact (measurable_pi_apply j).comp measurable_snd
    · exact measurable_const
  have h2 (j : Fin (J + 1)) : MemLp (fun x : Rows r (J + 1) => x.2 j) 2 ρ := memLp_pi_iff.1 (memLp_prod_iff.1 h.sq).2 j
  have hs (p : Fin (J + 1) → Prop) [DecidablePred p] : MemLp (fun x : Rows r (J + 1) => ∑ j : Fin (J + 1), if p j then x.2 j else 0) 2 ρ := by
    refine memLp_finsetSum _ fun j _ => ?_
    split_ifs
    · exact h2 j
    · exact MemLp.zero
  refine ⟨hm 0, hs _, fun a => ?_, fun i hi a => ?_⟩
  · have h3 := h.late 0 (Nat.succ_pos J) a
    rwa [h.first, sub_zero, one_mulVec] at h3
  · refine le_trans ?_ (h.late i hi a)
    have hg : Measurable[visible r J i] fun x : Rows r (J + 1) => ∑ j : Fin (J + 1), if 0 < j.1 ∧ j.1 ≤ i then x.2 j else 0 := by
      refine Finset.measurable_fun_sum _ fun j _ => ?_
      split_ifs with h4
      · exact shown_shift h4.2 j.2
      · exact measurable_const
    have hle := h.feed.le i
    have hdot : Measurable fun y : Fin r → ℝ => a ⬝ᵥ y := by unfold dotProduct; fun_prop
    rw [dot_condExp (hs _), rms_sq]
    have h5 := Access.condExp_best hle (dot_memLp (hs fun j => 0 < j.1) a) (dot_memLp (hs fun j => 0 < j.1 ∧ j.1 ≤ i) a) (hdot.comp hg).stronglyMeasurable
    refine h5.trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun x => ?_)))
    simp only
    rw [← dotProduct_sub, ← Finset.sum_sub_distrib]
    refine congrArg (fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2) (Finset.sum_congr rfl fun j _ => ?_)
    by_cases h6 : i < j.1
    · rw [if_pos h6, if_pos (by omega), if_neg (by omega), sub_zero]
    · by_cases h7 : 0 < j.1
      · rw [if_neg h6, if_pos h7, if_pos ⟨h7, by omega⟩, sub_self]
      · rw [if_neg h6, if_neg h7, if_neg (fun h => h7 h.1), sub_self]

/-- **Rows of nearly the allowed kind stay away from the cones.** The error and the distance do not depend on the number of
steps. -/
theorem loose_floor (hr : 0 < r) (Z : Paths r) {t u : ℝ} (hu : 0 < u) (hd : u ^ 2 < deltaRes Δ hr Z t) :
    ∃ e > 0, ∃ ε > 0, ∀ (J : ℕ) (T : ℕ → Mt r) (ρ : Measure (Rows r (J + 1))), Loosely Δ e J T ρ →
      ε < ∫ x, min 1 ‖Δ.push t (name Δ (x.2 0)) (exit u x)‖ ∂ρ := by
  obtain ⟨e, he, hno⟩ := slack_exists Δ hr Z hu.le hd
  obtain ⟨e₀, he₀⟩ : ∃ e₀, e₀ = min (e / 2) 1 := ⟨_, rfl⟩
  have he0 : 0 < e₀ := by rw [he₀]; positivity
  have he1 : e₀ ≤ e / 2 := by rw [he₀]; exact min_le_left _ _
  have he2 : e₀ ≤ 1 := by rw [he₀]; exact min_le_right _ _
  obtain ⟨q, hq⟩ : ∃ q, q = min (e / 16) (1 / 2) := ⟨_, rfl⟩
  have hq0 : 0 < q := by rw [hq]; positivity
  have hq1 : q ≤ e / 16 := by rw [hq]; exact min_le_left _ _
  have hq2 : q ≤ 1 / 2 := by rw [hq]; exact min_le_right _ _
  obtain ⟨L, hL, hL'⟩ := mend_small.{0} Δ t hu hq0
  obtain ⟨M', hM'⟩ := trim_exists.{0} r (C := 2 * r) (by positivity) hq0 (lt_of_lt_of_le one_pos hL)
  obtain ⟨ε, hε, h⟩ := hL' M'
  refine ⟨e₀, he0, ε, hε, fun J T ρ hρ => ?_⟩
  by_contra hcon
  have := hρ.prob
  have hD := hρ.slow
  obtain ⟨M, hM1, hM2, hM3⟩ := hM' _ ρ _ hD.meas hD.sq (slow_len he2 hD)
  obtain ⟨h1, h2⟩ := h (J + 1) T _ ρ _ _ _ e₀ _ hρ.sched hρ.feed he2 hD (not_lt.1 hcon) M hM1 hM2
  obtain ⟨T', ρ', hT⟩ := mend_traced Δ hρ.sched hρ.feed he1 he2 hD hu hq0 hq1 hq2 hM3 h1 h2
  exact hno (J + 1 + 1) T' ρ' (Nat.succ_pos _) hT
end Multi
#print axioms Multi.loose_floor
