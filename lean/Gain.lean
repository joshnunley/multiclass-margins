import Turn
/-! Near a facet of a cone the residual of the nearest point displacement is smaller than its
correlation with the vector, by an amount of order three halves in the remaining variance. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- The part of a difference of displacements that is lost, in terms of one wall. -/
theorem wall_gain (t : ℝ) {l j : Fin (r + 1)} (hj : j ≠ l) (z w : Ev r) :
    Δ.mul t l z j * -Δ.wall t l w j ≤ -⟪Δ.push t l z - Δ.push t l w, z - w⟫ - ‖Δ.push t l z - Δ.push t l w‖ ^ 2 := by
  have h1 : -⟪Δ.push t l z - Δ.push t l w, z - w⟫ - ‖Δ.push t l z - Δ.push t l w‖ ^ 2 =
      ⟪Δ.push t l z, Δ.near t l w - Δ.near t l z⟫ + ⟪Δ.push t l w, Δ.near t l z - Δ.near t l w⟫ := by
    have e : Δ.near t l z - Δ.near t l w = (z - w) + (Δ.push t l z - Δ.push t l w) := by simp only [Simplex.near]; abel
    have e2 : Δ.near t l w - Δ.near t l z = -((z - w) + (Δ.push t l z - Δ.push t l w)) := by rw [← e, neg_sub]
    rw [e, e2, inner_neg_right, ← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_add_right, inner_sub_right]; ring
  have h2 : 0 ≤ ⟪Δ.push t l w, Δ.near t l z - Δ.near t l w⟫ := Δ.push_pair (Δ.near_mem z) fun j _ h => h.le
  have h3 : Δ.mul t l z j * -Δ.wall t l w j ≤ ⟪Δ.push t l z, Δ.near t l w - Δ.near t l z⟫ := by
    rw [Simplex.push, sum_inner]
    have hn : ∀ i ∈ Finset.univ.erase l, Δ.mul t l z i * -Δ.wall t l w i ≤ ⟪Δ.mul t l z i • Δ.dir l i, Δ.near t l w - Δ.near t l z⟫ ∧
        0 ≤ ⟪Δ.mul t l z i • Δ.dir l i, Δ.near t l w - Δ.near t l z⟫ := by
      intro i hi
      have hi' := Finset.ne_of_mem_erase hi
      rw [real_inner_smul_left]
      rcases le_or_gt (Δ.wall t l z i) 0 with h0 | h0
      · have : Δ.mul t l z i = 0 := max_eq_right h0
        rw [this, zero_mul, zero_mul]; exact ⟨le_rfl, le_rfl⟩
      · rw [real_inner_comm, inner_sub_left, Δ.near_active hi' h0.le, Δ.near_dir w hi']
        have h4 := Δ.mul_nonneg (t := t) (l := l) w i
        have h5 : Δ.wall t l w i ≤ Δ.mul t l w i := le_max_left _ _
        have h6 := Δ.mul_nonneg (t := t) (l := l) z i
        exact ⟨mul_le_mul_of_nonneg_left (by linarith) h6, mul_nonneg h6 (by linarith)⟩
    exact (hn j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)).1.trans
      (Finset.single_le_sum (fun i hi => (hn i hi).2) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩))
  rw [h1]; linarith

/-- Gaussian vectors are near every point with positive probability. -/
theorem ball_pos (c : Ev r) {ε : ℝ} (hε : 0 < ε) : 0 < (stdGaussian (Ev r)).real (Metric.ball c ε) := by
  have h1 : Measure.IsOpenPosMeasure (gaussianReal 0 1) := (gaussianReal_absolutelyContinuous' 0 one_ne_zero).isOpenPosMeasure
  have h2 : (stdGaussian (Ev r)).IsOpenPosMeasure := by
    have h3 := map_pi_eq_stdGaussian (ι := Fin r)
    rw [← h3]
    exact (PiLp.continuous_toLp 2 _).isOpenPosMeasure_map (WithLp.toLp_surjective 2)
  exact ENNReal.toReal_pos (Metric.isOpen_ball.measure_pos _ ⟨c, Metric.mem_ball_self hε⟩).ne' (measure_ne_top _ _)

/-- Short intervals that are not far away have probability of the order of their length. -/
theorem short_interval {a b M : ℝ} (hab : a ≤ b) (h1 : -M ≤ a) (h2 : b ≤ M) :
    (b - a) * gaussianPDFReal 0 1 M ≤ (gaussianReal 0 1).real (Icc a b) := by
  rw [Measure.real, gaussianReal_apply_eq_integral _ one_ne_zero, ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Icc fun x _ => gaussianPDFReal_nonneg _ _ _)]
  have h3 : ∫ _ in Icc a b, gaussianPDFReal 0 1 M = (b - a) * gaussianPDFReal 0 1 M := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le hab, smul_eq_mul]
  rw [← h3]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Icc fun x hx => ?_
  rw [gaussianPDFReal, gaussianPDFReal]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  have h4 : x ^ 2 ≤ M ^ 2 := sq_le_sq' (by linarith [hx.1]) (by linarith [hx.2])
  simp only [sub_zero, NNReal.coe_one, mul_one]
  linarith

/-- **A wall is close with probability of the order of the distance.** The bound is uniform for bounded margins. -/
theorem wall_close {l j : Fin (r + 1)} (hj : j ≠ l) : ∃ c > 0, ∀ t q ε : ℝ, |t| ≤ 1 → 1 / 2 ≤ q → q ≤ 1 → 0 < ε → ε ≤ 1 →
    c * ε ≤ (stdGaussian (Ev r)).real {x | 0 ≤ Δ.wall t l (q • x) j ∧ Δ.wall t l (q • x) j ≤ ε} := by
  set n : Ev r := ‖Δ.dir l j‖⁻¹ • Δ.dir l j with hn
  have hd : ‖Δ.dir l j‖ = Real.sqrt 2 := Δ.dir_norm hj
  have hs2 : 0 < Real.sqrt 2 := by positivity
  have hs2' : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hn1 : ‖n‖ = 1 := by rw [hn, norm_smul, norm_inv, norm_norm, hd, inv_mul_cancel₀ hs2.ne']
  let M (y : Ev r) : ℝ := 4 * (6 * ‖y‖ + 3) + 1
  have hMc : Continuous M := by fun_prop
  have hφ : Integrable (fun y => gaussianPDFReal 0 1 (M y)) (stdGaussian (Ev r)) := by
    refine Integrable.mono' (g := fun _ => (Real.sqrt (2 * Real.pi * 1))⁻¹) (integrable_const _) ((measurable_gaussianPDFReal 0 1).comp hMc.measurable).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    refine mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)
    have : 0 ≤ (M y - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) := by positivity
    rw [neg_div]; linarith
  refine ⟨3⁻¹ * ∫ y, gaussianPDFReal 0 1 (M y) ∂(stdGaussian (Ev r)), mul_pos (by norm_num) ?_, fun t q ε ht hq0 hq1 hε0 hε1 => ?_⟩
  · exact (integral_pos_iff_support_of_nonneg (fun y => gaussianPDFReal_nonneg _ _ _) hφ).mpr (by
      have : Function.support (fun y => gaussianPDFReal 0 1 (M y)) = univ := by
        ext y; simp [(gaussianPDFReal_pos 0 1 (M y) one_ne_zero).ne']
      rw [this, measure_univ]; exact zero_lt_one)
  have hwc : Continuous fun x => Δ.wall t l (q • x) j := (wall_cont Δ t hj).comp (continuous_const_smul q)
  have hA : MeasurableSet {x | 0 ≤ Δ.wall t l (q • x) j ∧ Δ.wall t l (q • x) j ≤ ε} :=
    (measurableSet_le measurable_const hwc.measurable).inter (measurableSet_le hwc.measurable measurable_const)
  have hB := (onLine_cont n).measurable hA
  have h1 : (stdGaussian (Ev r)).real {x | 0 ≤ Δ.wall t l (q • x) j ∧ Δ.wall t l (q • x) j ≤ ε} =
      ∫ y, (gaussianReal 0 1).real {ξ | 0 ≤ Δ.wall t l (q • onLine n (y, ξ)) j ∧ Δ.wall t l (q • onLine n (y, ξ)) j ≤ ε} ∂(stdGaussian (Ev r)) := by
    conv_lhs => rw [← split_line hn1]
    rw [map_measureReal_apply (onLine_cont n).measurable hA, Measure.real, Measure.prod_apply hB,
      ← integral_toReal (measurable_measure_prodMk_left hB).aemeasurable (Eventually.of_forall fun y => measure_lt_top _ _)]
    rfl
  rw [h1, mul_right_comm, ← integral_const_mul]
  have hint : Integrable (fun y => (gaussianReal 0 1).real {ξ | 0 ≤ Δ.wall t l (q • onLine n (y, ξ)) j ∧ Δ.wall t l (q • onLine n (y, ξ)) j ≤ ε}) (stdGaussian (Ev r)) := by
    refine Integrable.mono' (g := fun _ => 1) (integrable_const _) (measurable_measure_prodMk_left hB).ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one
  refine integral_mono (hφ.const_mul _) hint fun y => ?_
  let ψ (ξ : ℝ) : ℝ := Δ.wall t l (q • onLine n (y, ξ)) j
  have hψc : Continuous ψ := hwc.comp ((onLine_cont n).comp (by fun_prop))
  have hdiff (ξ ζ : ℝ) : q • onLine n (y, ζ) - q • onLine n (y, ξ) = (q * (ζ - ξ)) • n := by simp only [onLine]; module
  have hlip (ξ ζ : ℝ) : |ψ ζ - ψ ξ| ≤ 3 * |ζ - ξ| := by
    refine (Δ.wall_lip _ _ hj).trans ?_
    rw [hdiff, norm_smul, hn1, mul_one, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ q)]
    nlinarith [abs_nonneg (ζ - ξ)]
  have hgrow {ξ ζ : ℝ} (h : ξ ≤ ζ) : ψ ζ + (ζ - ξ) / 4 ≤ ψ ξ := by
    have h2 := Δ.wall_grow (t := t) (l := l) (q • onLine n (y, ζ)) hj (s := q * (ζ - ξ) * ‖Δ.dir l j‖⁻¹) (by have := sub_nonneg.mpr h; positivity)
    have h3 : q • onLine n (y, ζ) - (q * (ζ - ξ) * ‖Δ.dir l j‖⁻¹) • Δ.dir l j = q • onLine n (y, ξ) := by
      rw [mul_smul, ← hn, ← hdiff, sub_sub_cancel]
    rw [h3] at h2
    refine le_trans (add_le_add le_rfl ?_) h2
    have h4 : 1 / 2 ≤ ‖Δ.dir l j‖⁻¹ := by rw [hd, one_div]; exact inv_anti₀ hs2 hs2'
    have h5 : 1 / 2 * (1 / 2) ≤ q * ‖Δ.dir l j‖⁻¹ := mul_le_mul hq0 h4 (by norm_num) (by linarith)
    nlinarith [sub_nonneg.mpr h]
  -- the value at zero is bounded
  have h00 : |ψ 0| ≤ 6 * ‖y‖ + 3 := by
    have a1 := Δ.wall_lip (t := t) (l := l) (q • onLine n (y, 0)) (t • Δ.v l) hj
    have a2 (i) (hi : i ≠ l) : Δ.gap t l (t • Δ.v l) i = 0 := by
      rw [Simplex.gap, real_inner_smul_left, real_inner_comm, Δ.dir_vertex hi, mul_one, sub_self]
    have a3 : Δ.lift t l (t • Δ.v l) = 0 := Δ.lift_unique (Finset.sum_eq_zero fun i hi => by rw [a2 i (Finset.ne_of_mem_erase hi), sub_zero, max_self])
    have a4 : Δ.wall t l (t • Δ.v l) j = 0 := by rw [Simplex.wall, a2 j hj, a3, sub_zero]
    rw [a4, sub_zero] at a1
    refine a1.trans ?_
    have b1 : ‖onLine n (y, 0)‖ ≤ 2 * ‖y‖ := by
      simp only [onLine, zero_smul, add_zero]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, hn1, mul_one, Real.norm_eq_abs]
      have := abs_real_inner_le_norm n y
      rw [hn1, one_mul] at this; linarith
    have b2 : ‖q • onLine n (y, 0)‖ ≤ 2 * ‖y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ q)]
      exact (mul_le_of_le_one_left (norm_nonneg _) hq1).trans b1
    have b3 : ‖t • Δ.v l‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs]; exact mul_le_one₀ ht (norm_nonneg _) (Δ.vertex_le l)
    have := norm_sub_le (q • onLine n (y, 0)) (t • Δ.v l)
    linarith
  obtain ⟨K, hK⟩ : ∃ K, K = 4 * |ψ 0| := ⟨_, rfl⟩
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have r1 : ψ K ≤ 0 := by have := hgrow hK0; have := le_abs_self (ψ 0); linarith
  have r2 : 0 ≤ ψ (-K) := by have := hgrow (neg_nonpos.mpr hK0); have := neg_abs_le (ψ 0); linarith
  obtain ⟨ξ₀, hξ, h0⟩ := intermediate_value_Icc' (by linarith : -K ≤ K) hψc.continuousOn ⟨r1, r2⟩
  have hKM : K + 1 ≤ M y := by simp only [M]; linarith
  have h3 := short_interval (a := ξ₀ - ε / 3) (b := ξ₀) (M := M y) (by linarith) (by linarith [hξ.1]) (by linarith [hξ.2])
  have h4 : Icc (ξ₀ - ε / 3) ξ₀ ⊆ {ξ | 0 ≤ Δ.wall t l (q • onLine n (y, ξ)) j ∧ Δ.wall t l (q • onLine n (y, ξ)) j ≤ ε} := by
    intro ξ hx
    have c1 := hgrow hx.2
    have c2 := hlip ξ₀ ξ
    rw [h0, sub_zero, abs_sub_comm, abs_of_nonneg (by linarith [hx.2] : 0 ≤ ξ₀ - ξ)] at c2
    exact ⟨show 0 ≤ ψ ξ by linarith [hx.2], (le_abs_self (ψ ξ)).trans (by linarith [hx.1])⟩
  refine le_trans (le_of_eq ?_) (h3.trans (measureReal_mono h4))
  ring

section Loss
variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X : A → Ev r}

/-- The bound for firmly monotone functions, with the part that is lost. -/
theorem var_gain (hX : MemLp X 2 ν) {W : A → Ev r} (hW : MemLp W 2 ν) (h0 : ∫ a, W a ∂ν = 0) {k : A × A → ℝ} (hk : Integrable k (ν.prod ν))
    (h : ∀ a b, ‖X a - X b‖ ^ 2 + k (a, b) ≤ -⟪X a - X b, W a - W b⟫) :
    ∫ a, ‖X a - ∫ b, X b ∂ν‖ ^ 2 ∂ν + 2⁻¹ * ∫ p, k p ∂(ν.prod ν) ≤ -∫ a, ⟪X a, W a⟫ ∂ν := by
  rw [var_double hX]
  have i1 : Integrable (fun p : A × A => ⟪X p.1, W p.1⟫) (ν.prod ν) := ip_int (hX.comp_fst _) (hW.comp_fst _)
  have i2 : Integrable (fun p : A × A => ⟪X p.2, W p.2⟫) (ν.prod ν) := ip_int (hX.comp_snd _) (hW.comp_snd _)
  have i3 : Integrable (fun p : A × A => ⟪X p.1, W p.2⟫) (ν.prod ν) := ip_int (hX.comp_fst _) (hW.comp_snd _)
  have i4 : Integrable (fun p : A × A => ⟪X p.2, W p.1⟫) (ν.prod ν) := ip_int (hX.comp_snd _) (hW.comp_fst _)
  have hd : MemLp (fun p : A × A => X p.1 - X p.2) 2 (ν.prod ν) := (hX.comp_fst _).sub (hX.comp_snd _)
  have h1 : ∫ p, (‖X p.1 - X p.2‖ ^ 2 + k p) ∂(ν.prod ν) ≤
      ∫ p : A × A, ((⟪X p.1, W p.2⟫ + ⟪X p.2, W p.1⟫) - (⟪X p.1, W p.1⟫ + ⟪X p.2, W p.2⟫)) ∂(ν.prod ν) := by
    refine integral_mono (hd.integrable_norm_pow'.add hk) ((i3.add i4).sub (i1.add i2)) fun p => (h p.1 p.2).trans (le_of_eq ?_)
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have a3 : ∫ p : A × A, ⟪X p.1, W p.2⟫ ∂(ν.prod ν) = 0 := by
    rw [integral_prod _ i3]; simp only
    simp_rw [integral_inner (hW.integrable one_le_two), h0, inner_zero_right, integral_zero]
  have a4 : ∫ p : A × A, ⟪X p.2, W p.1⟫ ∂(ν.prod ν) = 0 := by
    rw [integral_prod_symm _ i4]; simp only
    simp_rw [integral_inner (hW.integrable one_le_two), h0, inner_zero_right, integral_zero]
  have b1 := integral_sub (i3.add i4) (i1.add i2)
  have b2 := integral_add hd.integrable_norm_pow' hk
  simp only [Pi.add_apply] at b1 b2
  rw [b1, b2, integral_add i3 i4, integral_add i1 i2, a3, a4, integral_fun_fst (fun a => ⟪X a, W a⟫), integral_fun_snd (fun a => ⟪X a, W a⟫)] at h1
  simp only [probReal_univ, one_smul] at h1
  linarith
end Loss

/-- **The residual near the end of the path, from above.** -/
theorem spread_gain {l j : Fin (r + 1)} (hj : j ≠ l) : ∃ κ > 0, ∀ t s : ℝ, |t| ≤ 1 → 1 / 4 ≤ s → s < 1 →
    spread (Δ.push t l) s ≤ (1 - s) * -∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r)) - κ * ((1 - s) * Real.sqrt (1 - s)) := by
  obtain ⟨c, hc, hw⟩ := wall_close Δ hj
  set γ := stdGaussian (Ev r)
  set d := Δ.dir l j with hd
  let U := Metric.ball (-(3:ℝ) • d) (1 / 3)
  let U' := Metric.ball ((3:ℝ) • d) (1 / 3)
  have p1 : 0 < γ.real U := ball_pos _ (by norm_num)
  have p2 : 0 < γ.real U' := ball_pos _ (by norm_num)
  refine ⟨c * (γ.real U * γ.real U'), by positivity, fun t s ht hs0 hs1 => ?_⟩
  have h0 : 0 ≤ s := by linarith
  set ε := Real.sqrt (1 - s) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.mpr (by linarith)
  have hε1 : ε ≤ 1 := Real.sqrt_le_one.mpr (by linarith)
  have hεs : ε * ε = 1 - s := Real.mul_self_sqrt (by linarith)
  have hsq0 : 1 / 2 ≤ Real.sqrt s := Real.le_sqrt_of_sq_le (by norm_num; linarith)
  have hsq1 : Real.sqrt s ≤ 1 := Real.sqrt_le_one.mpr hs1.le
  have hf := push_tame Δ t l
  let S : Set (Ev r) := {x | 0 ≤ Δ.wall t l (Real.sqrt s • x) j ∧ Δ.wall t l (Real.sqrt s • x) j ≤ ε}
  have hwc : Continuous fun x => Δ.wall t l (Real.sqrt s • x) j := (wall_cont Δ t hj).comp (continuous_const_smul _)
  have hS : MeasurableSet S := (measurableSet_le measurable_const hwc.measurable).inter (measurableSet_le hwc.measurable measurable_const)
  have hUU : MeasurableSet (U ×ˢ U') := Metric.isOpen_ball.measurableSet.prod Metric.isOpen_ball.measurableSet
  have hG : MemLp (fun g : Ev r => ε • g) 2 γ := by
    have h : MemLp (ε • (id : Ev r → Ev r)) 2 γ := (IsGaussian.memLp_two_id (μ := γ)).const_smul _
    exact h
  have hz : ∫ g, ε • g ∂γ = 0 := by
    rw [integral_smul]; have : ∫ x : Ev r, x ∂γ = 0 := integral_id_stdGaussian
    rw [this, smul_zero]
  have hmix (x a b : Ev r) : ε • a - ε • b = mix s x a - mix s x b := by simp only [mix, ← hε]; abel
  have key (x : Ev r) : ∫ g, ‖dev (Δ.push t l) s (x, g)‖ ^ 2 ∂γ + S.indicator (fun _ => ε ^ 2 * (γ.real U * γ.real U')) x ≤
      -∫ g, ⟪Δ.push t l (mix s x g), ε • g⟫ ∂γ := by
    by_cases hx : x ∈ S
    · have h2 := var_gain (hf.slice s x) hG hz (k := (U ×ˢ U').indicator fun _ => 2 * ε ^ 2) ((integrable_const _).indicator hUU) fun a b => by
        rw [hmix x a b]
        have hg := wall_gain Δ t hj (mix s x a) (mix s x b)
        by_cases hab : (a, b) ∈ U ×ˢ U'
        · rw [indicator_of_mem hab]
          have ha : ‖a - -(3:ℝ) • d‖ < 1 / 3 := by have := hab.1; rwa [Metric.mem_ball, dist_eq_norm] at this
          have hb : ‖b - (3:ℝ) • d‖ < 1 / 3 := by have := hab.2; rwa [Metric.mem_ball, dist_eq_norm] at this
          have w1 : 2 * ε ≤ Δ.wall t l (mix s x a) j := by
            have a1 := Δ.wall_grow (t := t) (l := l) (Real.sqrt s • x) hj (s := 3 * ε) (by positivity)
            have a2 := Δ.wall_lip (t := t) (l := l) (Real.sqrt s • x - (3 * ε) • Δ.dir l j) (mix s x a) hj
            have a3 : (Real.sqrt s • x - (3 * ε) • Δ.dir l j) - mix s x a = -(ε • (a - -(3:ℝ) • d)) := by simp only [mix, ← hε, ← hd]; module
            rw [a3, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hε0] at a2
            have a4 := (abs_le.mp a2).2
            have a5 := hx.1
            nlinarith
          have w2 : ε ≤ -Δ.wall t l (mix s x b) j := by
            have a1 := Δ.wall_grow (t := t) (l := l) (Real.sqrt s • x + (3 * ε) • Δ.dir l j) hj (s := 3 * ε) (by positivity)
            rw [add_sub_cancel_right] at a1
            have a2 := Δ.wall_lip (t := t) (l := l) (mix s x b) (Real.sqrt s • x + (3 * ε) • Δ.dir l j) hj
            have a3 : mix s x b - (Real.sqrt s • x + (3 * ε) • Δ.dir l j) = ε • (b - (3:ℝ) • d) := by simp only [mix, ← hε, ← hd]; module
            rw [a3, norm_smul, Real.norm_eq_abs, abs_of_pos hε0] at a2
            have a4 := (abs_le.mp a2).2
            have a5 := hx.2
            nlinarith
          have w3 : 2 * ε ≤ Δ.mul t l (mix s x a) j := w1.trans (le_max_left _ _)
          have w4 : 2 * ε * ε ≤ Δ.mul t l (mix s x a) j * -Δ.wall t l (mix s x b) j := mul_le_mul w3 w2 hε0.le (by linarith)
          nlinarith
        · rw [indicator_of_notMem hab, add_zero]
          exact push_firm Δ t l _ _
      rw [indicator_of_mem hx]
      rw [integral_indicator_const _ hUU, measureReal_prod_prod, smul_eq_mul] at h2
      refine le_trans (le_of_eq ?_) h2
      simp only [dev, aver]; ring
    · rw [indicator_of_notMem hx, add_zero]
      refine var_firm (hf.slice s x) hG hz fun a b => ?_
      rw [hmix x a b]; exact push_firm Δ t l _ _
  have i0 := (hf.devL h0 hs1.le).integrable_norm_pow'
  have hSn : MemLp (fun p : Ev r × Ev r => ε • p.2) 2 (γ.prod γ) := by
    have h : MemLp (ε • fun p : Ev r × Ev r => p.2) 2 (γ.prod γ) := snd_L.const_smul _
    exact h
  have i1 : Integrable (fun p : Ev r × Ev r => ⟪Δ.push t l (mix s p.1 p.2), ε • p.2⟫) (γ.prod γ) := ip_int (hf.mixL h0 hs1.le) hSn
  have i2 : Integrable (S.indicator fun _ => ε ^ 2 * (γ.real U * γ.real U')) γ := (integrable_const _).indicator hS
  have h3 := integral_mono (i0.integral_prod_left.add i2) i1.integral_prod_left.neg key
  have h4 := integral_add i0.integral_prod_left i2
  simp only [Pi.add_apply, Pi.neg_apply] at h3 h4
  rw [h4, integral_neg, ← integral_prod _ i0, ← integral_prod _ i1, integral_indicator_const _ hS, smul_eq_mul, last_corr hf h0 hs1.le] at h3
  have h5 := hw t (Real.sqrt s) ε ht hsq0 hsq1 hε0 hε1
  have h6 := mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ ε ^ 2 * (γ.real U * γ.real U'))
  have h7 : spread (Δ.push t l) s = ∫ p, ‖dev (Δ.push t l) s p‖ ^ 2 ∂(γ.prod γ) := rfl
  rw [h7, ← hεs]
  rw [← hεs] at h3
  have h8 : c * ε * (ε ^ 2 * (γ.real U * γ.real U')) = c * (γ.real U * γ.real U') * (ε * ε * ε) := by ring
  rw [h8] at h6
  linarith
end Multi
#print axioms Multi.wall_close
#print axioms Multi.spread_gain
