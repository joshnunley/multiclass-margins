import Parts
/-! The lower bound at one date for a displacement that meets the margin. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

section Flow
variable {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow C (coin r) μ)

/-- The displacement to the nearest point. -/
def best (t : ℝ) (ω : Ω) : Ev r := move Δ t (Y.mark ω, Y.B 1 ω)
/-- Its prediction at a date. -/
def told (t s : ℝ) (ω : Ω) : Ev r := guess Δ (1 - C.S s) t (lab (Y.mark ω)) (Y.B s ω)
/-- The constant of a bend at a date. -/
def loss (C : Clock r) (s : ℝ) : ℝ := bend r * ((1 - C.S s).trace * Real.sqrt (1 - C.S s).trace)

theorem best_L (t : ℝ) : MemLp (best Δ Y t) 2 μ := (meets_move Y Δ t).2.1

theorem at_one (s : ℝ) (ω : Ω) : Y.B 1 ω = Y.B s ω + (Y.B 1 - Y.B s) ω := by rw [Pi.sub_apply, add_sub_cancel]

theorem told_meas {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (t : ℝ) : Measurable[Y.F s] (told Δ Y t s) := by
  have hZ : Measurable[Y.F s] fun ω => (Y.mark ω, Y.B s ω) := (Y.mark_meas.mono (Y.F.mono h0) le_rfl).prodMk (Y.adapted s h0 h1)
  have hg : Measurable fun p : Ev (r + 1) × Ev r => guess Δ (1 - C.S s) t (lab p.1) p.2 := label_meas fun l => guess_meas Δ (1 - C.S s) t l
  have e : told Δ Y t s = (fun p : Ev (r + 1) × Ev r => guess Δ (1 - C.S s) t (lab p.1) p.2) ∘ fun ω => (Y.mark ω, Y.B s ω) := by
    funext ω; rfl
  rw [e]
  exact hg.comp hZ

/-- The displacement as a function of the known part and the future. -/
def late (t : ℝ) (p : (Ev (r + 1) × Ev r) × Ev r) : Ev r := move Δ t (p.1.1, p.1.2 + p.2)

theorem late_meas (t : ℝ) : StronglyMeasurable (late Δ t) :=
  ((move_meas Δ t).comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_snd))).stronglyMeasurable

theorem best_late (t s : ℝ) : best Δ Y t = fun ω => late Δ t ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω) := by
  funext ω; simp only [best, late]; rw [← at_one]

theorem told_eq {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (t : ℝ) : μ[best Δ Y t | Y.F s] =ᵐ[μ] told Δ Y t s := by
  have hw := (B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1)
  have hZ : Measurable[Y.F s] fun ω => (Y.mark ω, Y.B s ω) := (Y.mark_meas.mono (Y.F.mono h0) le_rfl).prodMk (Y.adapted s h0 h1)
  have hlaw : μ.map (Y.B 1 - Y.B s) = gau (1 - C.S s) := by rw [Y.law s 1 h0 h1 le_rfl, C.last]
  have hi : Integrable (fun ω => late Δ t ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω)) μ := by
    rw [← best_late]; exact (best_L Δ Y t).integrable one_le_two
  have h2 := cond_fresh (Y.F.le s) hZ hw (Y.indep s 1 h0 h1 le_rfl) hlaw (late_meas Δ t) hi
  rw [best_late Δ Y t s]
  exact h2

theorem told_L {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (t : ℝ) : MemLp (told Δ Y t s) 2 μ :=
  (cond_memLp (Y.F.le s) (best_L Δ Y t)).ae_eq (told_eq Δ Y h0 h1 t)

/-- The mean correlation of the displacement with the remaining covariance. -/
def corrAt (t : ℝ) (Q : Mt r) : ℝ := ((r:ℝ) + 1)⁻¹ * ∑ l, -∫ z, ⟪Δ.push t l z, act Q z⟫ ∂(stdGaussian (Ev r))

theorem mean_le {f : Fin (r + 1) → ℝ} {K : ℝ} (h : ∀ l, f l ≤ K) : ((r:ℝ) + 1)⁻¹ * ∑ l, f l ≤ K := by
  have h2 := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin (r + 1)))) => h l
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  rw [inv_mul_le_iff₀ (by positivity)]; exact h2

theorem res_low (hC : C.S 0 = 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq : (1 - C.S s).trace ≤ 1 / 2) (t : ℝ) :
    corrAt Δ t (1 - C.S s) - 2⁻¹ * loss C s ≤ ∫ ω, ‖(best Δ Y t - told Δ Y t s) ω‖ ^ 2 ∂μ := by
  have hS := past_psd hC h0 h1
  have hQ := next_psd (C := C) h0 h1
  have hSQ : C.S s + (1 - C.S s) = 1 := add_sub_cancel _ _
  have h2 := (mean_parts Y hC h0 h1 (f := fun l p => ‖Δ.push t l (p.1 + p.2) - guess Δ (1 - C.S s) t l p.1‖ ^ 2)
    (fun l => (((Δ.push_cont.measurable.comp (measurable_fst.add measurable_snd)).sub ((guess_meas Δ (1 - C.S s) t l).comp measurable_fst)).norm.pow_const 2))
    fun l => ((push_sum_L Δ hS hQ hSQ t l).sub ((guess_L Δ hS hQ hSQ t l).comp_fst _)).integrable_norm_pow').2
  have h3 : ∫ ω, ‖(best Δ Y t - told Δ Y t s) ω‖ ^ 2 ∂μ =
      ∫ ω, ‖Δ.push t (lab (Y.mark ω)) (Y.B s ω + (Y.B 1 - Y.B s) ω) - guess Δ (1 - C.S s) t (lab (Y.mark ω)) (Y.B s ω)‖ ^ 2 ∂μ := by
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [← at_one]; rfl
  rw [h3, h2]
  have h4 := Finset.sum_le_sum fun l (_ : l ∈ (Finset.univ : Finset (Fin (r + 1)))) => guess_low Δ hS hQ hSQ t l
  have h5 := mean_le (r := r) (f := fun l => 2⁻¹ * ∫ p, kink Δ t 0 l p ∂((gau (C.S s)).prod ((gau (1 - C.S s)).prod (gau (1 - C.S s)))))
    (K := 2⁻¹ * loss C s) fun l => mul_le_mul_of_nonneg_left (kink_small Δ hS hQ hSQ hq t le_rfl zero_le_one l) (by norm_num)
  rw [Finset.sum_sub_distrib] at h4
  have h6 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ((r:ℝ) + 1)⁻¹)
  rw [mul_sub] at h6
  rw [corrAt]
  linarith

/-- The mean of the bends over the second completion. -/
def tuck (t β : ℝ) (Q : Mt r) (l : Fin (r + 1)) (p : Ev r × Ev r) : ℝ := ∫ w', kink Δ t β l (p.1, (p.2, w')) ∂(gau Q)

theorem tuck_mean (hC : C.S 0 = 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq : (1 - C.S s).trace ≤ 1 / 2) (t : ℝ) {β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) :
    Integrable (fun ω => tuck Δ t β (1 - C.S s) (lab (Y.mark ω)) (Y.B s ω, (Y.B 1 - Y.B s) ω)) μ ∧
    ∫ ω, tuck Δ t β (1 - C.S s) (lab (Y.mark ω)) (Y.B s ω, (Y.B 1 - Y.B s) ω) ∂μ ≤ loss C s := by
  have hS := past_psd hC h0 h1
  have hQ := next_psd (C := C) h0 h1
  have hSQ : C.S s + (1 - C.S s) = 1 := add_sub_cancel _ _
  have hkm (l) : Measurable fun q : (Ev r × Ev r) × Ev r => kink Δ t β l (q.1.1, (q.1.2, q.2)) := (kink_meas Δ t β l).comp MeasurableEquiv.prodAssoc.measurable
  have hki (l) : Integrable (fun q : (Ev r × Ev r) × Ev r => kink Δ t β l (q.1.1, (q.1.2, q.2))) (((gau (C.S s)).prod (gau (1 - C.S s))).prod (gau (1 - C.S s))) := by
    have h2 := kink_int Δ (S := C.S s) (Q := 1 - C.S s) t β l
    rw [← Measure.prodAssoc_prod] at h2
    exact h2.comp_measurable MeasurableEquiv.prodAssoc.measurable
  have hk1 (l) : Integrable (tuck Δ t β (1 - C.S s) l) ((gau (C.S s)).prod (gau (1 - C.S s))) := (hki l).integral_prod_left
  have hk2 (l) : ∫ p, tuck Δ t β (1 - C.S s) l p ∂((gau (C.S s)).prod (gau (1 - C.S s))) ≤ loss C s := by
    refine le_trans (le_of_eq ?_) (kink_small Δ hS hQ hSQ hq t b0 b1 l)
    rw [← Measure.prodAssoc_prod, integral_map MeasurableEquiv.prodAssoc.measurable.aemeasurable (kink_meas Δ t β l).aestronglyMeasurable]
    exact (integral_prod _ (hki l)).symm
  obtain ⟨n1, n2⟩ := mean_parts Y hC h0 h1 (f := tuck Δ t β (1 - C.S s)) (fun l => ((hkm l).stronglyMeasurable.integral_prod_right' (ν := gau (1 - C.S s))).measurable) hk1
  exact ⟨n1, by rw [n2]; exact mean_le hk2⟩

/-- The gain from moving a feasible displacement, given a past. -/
theorem turn_mean (t : ℝ) {β : ℝ} (b0 : 0 ≤ β) (Q : Mt r) {l : Fin (r + 1)} {b w e : Ev r} (hy : Δ.near t l (b + w) + e ∈ Δ.cone l t) :
    -(β ^ 2 * tuck Δ t β Q l (b, w)) ≤ ‖e‖ ^ 2 + 2 * ⟪e, Δ.push t l (b + w) + β • (Δ.push t l (b + w) - guess Δ Q t l b)⟫ := by
  have hi1 := (push_slice Δ Q t l b).integrable one_le_two
  have c1 : Integrable (fun _ : Ev r => Δ.push t l (b + w)) (gau Q) := integrable_const _
  have c2 : Integrable (fun w' => β • (Δ.push t l (b + w) - Δ.push t l (b + w'))) (gau Q) := (c1.sub hi1).smul β
  have c3 : Integrable (fun w' => Δ.push t l (b + w) + β • (Δ.push t l (b + w) - Δ.push t l (b + w'))) (gau Q) := c1.add c2
  have hi2 : Integrable (fun w' => ⟪e, Δ.push t l (b + w) + β • (Δ.push t l (b + w) - Δ.push t l (b + w'))⟫) (gau Q) := c3.const_inner e
  have hi3 : ∫ w', ⟪e, Δ.push t l (b + w) + β • (Δ.push t l (b + w) - Δ.push t l (b + w'))⟫ ∂(gau Q) =
      ⟪e, Δ.push t l (b + w) + β • (Δ.push t l (b + w) - guess Δ Q t l b)⟫ := by
    rw [integral_inner c3, integral_add c1 c2, integral_smul, integral_sub c1 hi1]
    simp only [integral_const, probReal_univ, one_smul]; rfl
  have hk : Integrable (fun w' => kink Δ t β l (b, (w, w'))) (gau Q) := by
    have hW : MemLp (fun w' : Ev r => w - w') 2 (gau Q) := (memLp_const w).sub (gau_L Q)
    refine hW.integrable_norm_pow'.mono' ((kink_meas Δ t β l).comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun w' => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (kink_nonneg Δ t β l _)]; exact kink_le Δ t β l _
  have c4 : Integrable (fun _ : Ev r => ‖e‖ ^ 2) (gau Q) := integrable_const _
  have c5 : Integrable (fun w' => -(β ^ 2 * kink Δ t β l (b, (w, w')))) (gau Q) := (hk.const_mul (β ^ 2)).neg
  have hin := integral_mono c5 (c4.add (hi2.const_mul 2)) fun w' => turn_low Δ t b0 (w' := w') hy
  have a3 := integral_add c4 (hi2.const_mul 2)
  simp only [Pi.add_apply] at a3 hin
  rw [a3, integral_const_mul, hi3, integral_neg, integral_const_mul] at hin
  simpa [tuck] using hin

/-- **The cost of a change.** -/
theorem change_low (hC : C.S 0 = 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq : (1 - C.S s).trace ≤ 1 / 2) {t β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1)
    {D : Ω → Ev r} (hD : Meets Y Δ t D) :
    -(β ^ 2 * loss C s) ≤ ∫ ω, (‖D ω - best Δ Y t ω‖ ^ 2 +
      2 * ⟪D ω - best Δ Y t ω, best Δ Y t ω + β • (best Δ Y t ω - told Δ Y t s ω)⟫) ∂μ := by
  obtain ⟨d1, d2, d3⟩ := hD
  have hR := best_L Δ Y t
  have hG := told_L Δ Y h0 h1 t
  have he : MemLp (fun ω => D ω - best Δ Y t ω) 2 μ := d2.sub hR
  have hU : MemLp (fun ω => best Δ Y t ω + β • (best Δ Y t ω - told Δ Y t s ω)) 2 μ := hR.add ((hR.sub hG).const_smul β)
  obtain ⟨n1, n2⟩ := tuck_mean Δ Y hC h0 h1 hq t b0 b1
  have n4 : ∫ ω, -(β ^ 2 * tuck Δ t β (1 - C.S s) (lab (Y.mark ω)) (Y.B s ω, (Y.B 1 - Y.B s) ω)) ∂μ ≤ ∫ ω, (‖D ω - best Δ Y t ω‖ ^ 2 +
      2 * ⟪D ω - best Δ Y t ω, best Δ Y t ω + β • (best Δ Y t ω - told Δ Y t s ω)⟫) ∂μ := by
    refine integral_mono_ae (n1.const_mul _).neg (he.integrable_norm_pow'.add ((ip_int he hU).const_mul 2)) ?_
    filter_upwards [d3] with ω hω
    have q2 : best Δ Y t ω = Δ.push t (lab (Y.mark ω)) (Y.B s ω + (Y.B 1 - Y.B s) ω) := by simp only [best, move]; rw [← at_one]
    have hy : Δ.near t (lab (Y.mark ω)) (Y.B s ω + (Y.B 1 - Y.B s) ω) + (D ω - best Δ Y t ω) ∈ Δ.cone (lab (Y.mark ω)) t := by
      have : Δ.near t (lab (Y.mark ω)) (Y.B s ω + (Y.B 1 - Y.B s) ω) + (D ω - best Δ Y t ω) = Y.B 1 ω + D ω := by
        simp only [Simplex.near, q2]; rw [at_one Y s ω]; abel
      rw [this]; exact hω
    have h2 := turn_mean Δ t b0 (1 - C.S s) hy
    rw [← q2] at h2
    exact h2
  refine le_trans ?_ n4
  rw [integral_neg, integral_const_mul, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left n2 (sq_nonneg _)

/-- **The lower bound at one date.** -/
theorem date_low (hC : C.S 0 = 0) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hq : (1 - C.S s).trace ≤ 1 / 2) {t β : ℝ} (b0 : 0 ≤ β) (b1 : β ≤ 1) (hr : 0 < r)
    {D : Ω → Ev r} (hD : Meets Y Δ t D) :
    r * base Δ t + β * corrAt Δ t (1 - C.S s) - (β / 2 + β ^ 2) * loss C s ≤
      ∫ ω, ‖D ω‖ ^ 2 ∂μ + β * ∫ ω, ‖(D - μ[D | Y.F s]) ω‖ ^ 2 ∂μ := by
  have hch := change_low Δ Y hC h0 h1 hq b0 b1 hD
  have hres := res_low Δ Y hC h0 h1 hq t
  obtain ⟨d1, d2, d3⟩ := hD
  have hc := told_eq Δ Y h0 h1 t
  have hGm := told_meas Δ Y h0 h1 t
  have hR := best_L Δ Y t
  have hG := told_L Δ Y h0 h1 t
  have p6 : ∫ ω, ‖best Δ Y t ω‖ ^ 2 ∂μ = r * base Δ t := by
    have h2 := (mean_last Y hC (f := fun l z => ‖Δ.push t l z‖ ^ 2) (fun l => (Δ.push_cont.norm.pow 2).measurable) (norm_int_sq Δ t)).2
    have hr' : (r:ℝ) ≠ 0 := by exact_mod_cast hr.ne'
    rw [base_eq, mul_inv_cancel_left₀ hr', ← smul_eq_mul, ← h2]; rfl
  generalize best Δ Y t = R at *
  generalize told Δ Y t s = G at *
  have hX : MemLp (R - G) 2 μ := hR.sub hG
  let e (ω : Ω) : Ev r := D ω - R ω
  have he : MemLp e 2 μ := d2.sub hR
  have hU : MemLp (fun ω => R ω + β • (R ω - G ω)) 2 μ := hR.add (hX.const_smul β)
  have hDr := res_memLp (Y.F.le s) d2
  have hPD := cond_memLp (Y.F.le s) d2
  have o1 : ∫ ω, ⟪(μ[D | Y.F s]) ω, (R - G) ω⟫ ∂μ = 0 := by
    have := res_orth (Y.F.le s) hR hPD stronglyMeasurable_condExp.aestronglyMeasurable
    rw [← this]
    exact integral_congr_ae (hc.mono fun ω hω => by simp only [Pi.sub_apply, hω])
  have o2 : ∫ ω, ⟪G ω, (R - G) ω⟫ ∂μ = 0 := by
    have := res_orth (Y.F.le s) hR hG hGm.aestronglyMeasurable
    rw [← this]
    exact integral_congr_ae (hc.mono fun ω hω => by simp only [Pi.sub_apply, hω])
  have p1 : 2 * ∫ ω, ⟪D ω, (R - G) ω⟫ ∂μ - ∫ ω, ‖(R - G) ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖(D - μ[D | Y.F s]) ω‖ ^ 2 ∂μ := by
    have h2 : ∫ ω, ⟪D ω, (R - G) ω⟫ ∂μ = ∫ ω, ⟪(D - μ[D | Y.F s]) ω, (R - G) ω⟫ ∂μ := by
      have h3 := integral_sub (ip_int d2 hX) (ip_int hPD hX)
      rw [o1, sub_zero] at h3
      rw [← h3]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.sub_apply, inner_sub_left])
    have h4 := integral_sub ((ip_int hDr hX).const_mul 2) hX.integrable_norm_pow'
    rw [h2, ← integral_const_mul]
    refine le_trans (le_of_eq h4.symm) (integral_mono (((ip_int hDr hX).const_mul 2).sub hX.integrable_norm_pow') hDr.integrable_norm_pow' fun ω => ?_)
    have h5 := norm_sub_sq_real ((D - μ[D | Y.F s]) ω) ((R - G) ω)
    have h6 := sq_nonneg ‖(D - μ[D | Y.F s]) ω - (R - G) ω‖
    simp only [Pi.sub_apply] at h5 h6 ⊢
    linarith
  have p2 : ∫ ω, ⟪R ω, (R - G) ω⟫ ∂μ = ∫ ω, ‖(R - G) ω‖ ^ 2 ∂μ := by
    have h3 := integral_sub (ip_int hR hX) (ip_int hG hX)
    rw [o2, sub_zero] at h3
    rw [← h3]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.sub_apply, ← inner_sub_left, real_inner_self_eq_norm_sq])
  have p3 : ∫ ω, ⟪D ω, (R - G) ω⟫ ∂μ = ∫ ω, ‖(R - G) ω‖ ^ 2 ∂μ + ∫ ω, ⟪e ω, (R - G) ω⟫ ∂μ := by
    rw [← p2, ← integral_add (ip_int hR hX) (ip_int he hX)]
    exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [← inner_add_left, e, add_sub_cancel])
  have p4 : ∫ ω, ‖D ω‖ ^ 2 ∂μ = ∫ ω, ‖R ω‖ ^ 2 ∂μ + (∫ ω, ‖e ω‖ ^ 2 ∂μ + 2 * ∫ ω, ⟪e ω, R ω⟫ ∂μ) := by
    have i2 := (ip_int he hR).const_mul 2
    have z1 := integral_add he.integrable_norm_pow' i2
    have z2 := integral_add hR.integrable_norm_pow' (he.integrable_norm_pow'.add i2)
    simp only [Pi.add_apply] at z1 z2
    rw [z1, integral_const_mul] at z2
    rw [← z2]
    refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    have : D ω = e ω + R ω := by simp only [e, sub_add_cancel]
    simp only
    rw [this, norm_add_sq_real]; ring
  have p5 : ∫ ω, (‖e ω‖ ^ 2 + 2 * ⟪e ω, R ω + β • (R ω - G ω)⟫) ∂μ = ∫ ω, ‖e ω‖ ^ 2 ∂μ + 2 * ∫ ω, ⟪e ω, R ω⟫ ∂μ + 2 * β * ∫ ω, ⟪e ω, (R - G) ω⟫ ∂μ := by
    rw [integral_add he.integrable_norm_pow' ((ip_int he hU).const_mul 2), integral_const_mul]
    have h2 : ∫ ω, ⟪e ω, R ω + β • (R ω - G ω)⟫ ∂μ = ∫ ω, ⟪e ω, R ω⟫ ∂μ + β * ∫ ω, ⟪e ω, (R - G) ω⟫ ∂μ := by
      rw [← integral_const_mul, ← integral_add (ip_int he hR) ((ip_int he hX).const_mul β)]
      exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [inner_add_right, real_inner_smul_right, Pi.sub_apply])
    rw [h2]; ring
  have p7 := mul_le_mul_of_nonneg_left p1 b0
  have p8 := mul_le_mul_of_nonneg_left hres b0
  have hch : -(β ^ 2 * loss C s) ≤ ∫ ω, (‖e ω‖ ^ 2 + 2 * ⟪e ω, R ω + β • (R ω - G ω)⟫) ∂μ := hch
  rw [p5] at hch
  rw [p3] at p7
  rw [p4, p6]
  linarith
end Flow
end Multi
#print axioms Multi.date_low
