import Rule
import Sym
import Gauss
/-! The schedule with equal steps in all directions. For a symmetric displacement both the initial
charge and all residuals are scalar, so its cost at every price is controlled by one function of time. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- The schedule `S_s = s I`. -/
def line (r : ℕ) : Clock r where
  S s := s • 1
  root := by rw [zero_smul]; exact PosSemidef.zero
  last := one_smul _ _
  mono s t _ h _ := by rw [← sub_smul]; exact PosSemidef.one.smul (sub_nonneg.mpr h)
  cont := (continuous_id.smul continuous_const).continuousOn

theorem line_zero : (line r).S 0 = 0 := zero_smul _ _

/-- A Gaussian vector split at the time `s`. -/
def mix (s : ℝ) (x g : Ev r) : Ev r := Real.sqrt s • x + Real.sqrt (1 - s) • g

theorem mix_cont (s : ℝ) : Continuous fun p : Ev r × Ev r => mix s p.1 p.2 := by unfold mix; fun_prop

/-- Continuous maps of linear growth. -/
def Tame (f : Ev r → Ev r) : Prop := Continuous f ∧ ∃ a b, 0 ≤ a ∧ 0 ≤ b ∧ ∀ z, ‖f z‖ ≤ a * ‖z‖ + b

theorem push_tame (Δ : Simplex r) (t : ℝ) (l : Fin (r + 1)) : Tame (Δ.push t l) :=
  ⟨Δ.push_cont, 1, |t|, zero_le_one, abs_nonneg t, fun z => by rw [one_mul]; exact push_size Δ t l z⟩

/-- The prediction of `f` at the time `s`. -/
def aver (f : Ev r → Ev r) (s : ℝ) (x : Ev r) : Ev r := ∫ g, f (mix s x g) ∂(stdGaussian (Ev r))
/-- What is not predicted at the time `s`. -/
def dev (f : Ev r → Ev r) (s : ℝ) (p : Ev r × Ev r) : Ev r := f (mix s p.1 p.2) - aver f s p.1
/-- Its mean square. -/
def spread (f : Ev r → Ev r) (s : ℝ) : ℝ := ∫ p, ‖dev f s p‖ ^ 2 ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r)))

section Tame
variable {f : Ev r → Ev r}

theorem mix_le {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x g : Ev r) : ‖mix s x g‖ ≤ ‖x‖ + ‖g‖ := by
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr h1)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (Real.sqrt_le_one.mpr (by linarith))

theorem Tame.memLp (hf : Tame f) : MemLp f 2 (stdGaussian (Ev r)) := by
  obtain ⟨hc, a, b, ha, hb, h⟩ := hf
  have h2 : MemLp (fun z : Ev r => a * ‖z‖ + b) 2 (stdGaussian (Ev r)) :=
    ((IsGaussian.memLp_two_id (μ := stdGaussian (Ev r))).norm.const_mul a).add (memLp_const b)
  exact h2.mono hc.aestronglyMeasurable (Eventually.of_forall fun z => (h z).trans (le_abs_self _))

theorem fst_L : MemLp (fun p : Ev r × Ev r => p.1) 2 ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (Ev r))).comp_fst _
theorem snd_L : MemLp (fun p : Ev r × Ev r => p.2) 2 ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) :=
  (IsGaussian.memLp_two_id (μ := stdGaussian (Ev r))).comp_snd _

theorem Tame.mixL (hf : Tame f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    MemLp (fun p : Ev r × Ev r => f (mix s p.1 p.2)) 2 ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) := by
  obtain ⟨hc, a, b, ha, hb, h⟩ := hf
  refine (((fst_L.norm.add snd_L.norm).const_mul a).add (memLp_const b)).mono (hc.comp (mix_cont s)).aestronglyMeasurable
    (Eventually.of_forall fun p => (h _).trans (le_trans ?_ (le_abs_self _)))
  exact add_le_add (mul_le_mul_of_nonneg_left (mix_le h0 h1 _ _) ha) le_rfl

theorem Tame.slice (hf : Tame f) (s : ℝ) (x : Ev r) : MemLp (fun g => f (mix s x g)) 2 (stdGaussian (Ev r)) := by
  refine Tame.memLp ⟨hf.1.comp ((mix_cont s).comp (Continuous.prodMk_right x)), ?_⟩
  obtain ⟨hc, a, b, ha, hb, h⟩ := hf
  refine ⟨a * Real.sqrt (1 - s), a * (Real.sqrt s * ‖x‖) + b, by positivity, by positivity, fun g => (h _).trans ?_⟩
  have : ‖mix s x g‖ ≤ Real.sqrt s * ‖x‖ + Real.sqrt (1 - s) * ‖g‖ := by
    refine (norm_add_le _ _).trans (le_of_eq ?_)
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (Real.sqrt_nonneg _)]
  nlinarith

theorem Tame.aver_meas (hf : Tame f) (s : ℝ) : Measurable (aver f s) :=
  ((hf.1.comp (mix_cont s)).stronglyMeasurable.integral_prod_right' (ν := stdGaussian (Ev r))).measurable

theorem Tame.averL (hf : Tame f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : MemLp (aver f s) 2 (stdGaussian (Ev r)) := by
  have hm := hf.aver_meas s
  obtain ⟨hc, a, b, ha, hb, h⟩ := hf
  set m := ∫ g : Ev r, ‖g‖ ∂(stdGaussian (Ev r))
  refine MemLp.mono (g := fun x : Ev r => a * (‖x‖ + m) + b) ?_ hm.aestronglyMeasurable (Eventually.of_forall fun x => le_trans ?_ (le_abs_self _))
  · exact ((((IsGaussian.memLp_two_id (μ := stdGaussian (Ev r))).norm.add (memLp_const m)).const_mul a).add (memLp_const b))
  · have hi : Integrable (fun g : Ev r => a * (‖x‖ + ‖g‖) + b) (stdGaussian (Ev r)) :=
      (((integrable_const _).add id_int.norm).const_mul a).add (integrable_const _)
    refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun g => (h _).trans
      (add_le_add (mul_le_mul_of_nonneg_left (mix_le h0 h1 x g) ha) le_rfl))).trans (le_of_eq ?_)
    have a1 : ∫ g : Ev r, (‖x‖ + ‖g‖) ∂(stdGaussian (Ev r)) = ‖x‖ + m := by
      rw [integral_add (integrable_const _) id_int.norm]; simp [m]
    have a2 : ∫ g : Ev r, (a * (‖x‖ + ‖g‖) + b) ∂(stdGaussian (Ev r)) = ∫ g : Ev r, a * (‖x‖ + ‖g‖) ∂(stdGaussian (Ev r)) + ∫ _ : Ev r, b ∂(stdGaussian (Ev r)) :=
      integral_add (((integrable_const _).add id_int.norm).const_mul a) (integrable_const _)
    rw [a2, integral_const_mul, a1]; simp

theorem Tame.devL (hf : Tame f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : MemLp (dev f s) 2 ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) :=
  (hf.mixL h0 h1).sub ((hf.averL h0 h1).comp_fst _)
end Tame

theorem gau_scale {s : ℝ} (hs : 0 ≤ s) : gau (s • (1 : Mt r)) = (stdGaussian (Ev r)).map fun x => Real.sqrt s • x := by
  have h1 : (Real.sqrt s • (1 : Mt r)).IsHermitian := by
    rw [Matrix.IsHermitian, conjTranspose_smul, conjTranspose_one]; simp
  have h2 := gau_map (a := (1 : Mt r)) PosSemidef.one h1
  have e : (act (Real.sqrt s • (1 : Mt r)) : Ev r → Ev r) = fun x => Real.sqrt s • x := by
    funext x; rw [act_smul]; simp [act]
  rw [e, gau_one, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hs] at h2
  exact h2.symm

section Flow
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow (line r) (coin r) μ) (P : Price r)

/-- The label, the past and the future at a time. -/
theorem split_law {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : μ.map (fun ω => ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω)) =
    ((coin r).prod ((stdGaussian (Ev r)).map fun x => Real.sqrt s • x)).prod ((stdGaussian (Ev r)).map fun x => Real.sqrt (1 - s) • x) := by
  have hd := (B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1)
  have hm : Measurable[Y.F s] fun ω => (Y.mark ω, Y.B s ω) := (Y.mark_meas.mono (Y.F.mono h0) le_rfl).prodMk (Y.adapted s h0 h1)
  rw [law_prod (Y.F.le s) hm hd (Y.indep s 1 h0 h1 le_rfl), Y.law s 1 h0 h1 le_rfl]
  have e1 : (line r).S 1 - (line r).S s = (1 - s) • 1 := by simp only [line, sub_smul]
  rw [e1, gau_scale (sub_nonneg.mpr h1)]
  congr 1
  have hd2 := (B_meas Y h0 h1).sub (B_meas Y le_rfl zero_le_one)
  have h2 := law_prod (Y.F.le 0) Y.mark_meas hd2 (Y.indep 0 s le_rfl h0 h1)
  have e2 : (line r).S s - (line r).S 0 = s • 1 := by rw [line_zero, sub_zero]; rfl
  rw [Y.mark_law, Y.law 0 s le_rfl h0 h1, e2, gau_scale h0] at h2
  rw [← h2]
  refine Measure.map_congr ?_
  filter_upwards [start_ae Y line_zero] with ω h
  rw [Pi.sub_apply, h, sub_zero]

variable {f : Fin (r + 1) → Ev r → Ev r} (hf : ∀ l, Tame (f l))
include hf

theorem line_L : MemLp (fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) 2 μ := by
  have h1 := mean_last Y line_zero (f := fun l z => ‖f l z‖ ^ 2) (fun l => ((hf l).1.norm.pow 2).measurable)
    fun l => (hf l).memLp.integrable_norm_pow'
  refine (memLp_two_iff_integrable_sq_norm ?_).mpr h1.1
  exact ((label_meas fun l => (hf l).1.measurable).comp ((mark_meas' Y).prodMk (B_meas Y zero_le_one le_rfl))).aestronglyMeasurable

/-- The residual at a time, in terms of two independent Gaussian vectors. -/
theorem line_res {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (M : Mt r) :
    (M * Y.res (fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) s).trace =
      ((r:ℝ) + 1)⁻¹ * ∑ l, (M * second ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) (dev (f l) s)).trace := by
  set γ := stdGaussian (Ev r) with hγ
  have hL := line_L Y hf
  have hd := (B_meas Y zero_le_one le_rfl).sub (B_meas Y h0 h1)
  have hZ : Measurable[Y.F s] fun ω => (Y.mark ω, Y.B s ω) := (Y.mark_meas.mono (Y.F.mono h0) le_rfl).prodMk (Y.adapted s h0 h1)
  have e1 : (line r).S 1 - (line r).S s = (1 - s) • 1 := by simp only [line, sub_smul]
  have hlaw : μ.map (Y.B 1 - Y.B s) = γ.map fun x => Real.sqrt (1 - s) • x := by
    rw [Y.law s 1 h0 h1 le_rfl, e1, gau_scale (sub_nonneg.mpr h1)]
  have hfm : Measurable fun p : Ev (r + 1) × Ev r => f (lab p.1) p.2 := label_meas fun l => (hf l).1.measurable
  let Ψ (p : (Ev (r + 1) × Ev r) × Ev r) : Ev r := f (lab p.1.1) (p.1.2 + p.2)
  have hΨ : StronglyMeasurable Ψ := (hfm.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).add measurable_snd))).stronglyMeasurable
  have hs1 : Measurable fun x : Ev r => Real.sqrt (1 - s) • x := measurable_const_smul _
  have hs0 : Measurable fun x : Ev r => Real.sqrt s • x := measurable_const_smul _
  have : IsProbabilityMeasure (γ.map fun x => Real.sqrt (1 - s) • x) := Measure.isProbabilityMeasure_map hs1.aemeasurable
  have : IsProbabilityMeasure (γ.map fun x => Real.sqrt s • x) := Measure.isProbabilityMeasure_map hs0.aemeasurable
  have hD : (fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) = fun ω => Ψ ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω) := by
    funext ω; simp only [Ψ, Pi.sub_apply, add_sub_cancel]
  have h2 := cond_fresh (Y.F.le s) hZ hd (Y.indep s 1 h0 h1 le_rfl) hlaw hΨ (by rw [← hD]; exact hL.integrable one_le_two)
  let Φ (p : (Ev (r + 1) × Ev r) × Ev r) : Ev r := Ψ p - ∫ x, Ψ (p.1, x) ∂(γ.map fun x => Real.sqrt (1 - s) • x)
  have hΦ : Measurable Φ := hΨ.measurable.sub ((hΨ.integral_prod_right' (ν := γ.map fun x => Real.sqrt (1 - s) • x)).measurable.comp measurable_fst)
  have h3 : (fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) - μ[fun ω => f (lab (Y.mark ω)) (Y.B 1 ω) | Y.F s] =ᵐ[μ]
      fun ω => Φ ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω) := by
    rw [hD]
    filter_upwards [h2] with ω hω
    rw [Pi.sub_apply, hω]
  have hR := res_memLp (Y.F.le s) hL
  rw [Flow.res, trace_second hR]
  have h4 : ∫ ω, ⟪((fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) - μ[fun ω => f (lab (Y.mark ω)) (Y.B 1 ω) | Y.F s]) ω,
      act M (((fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) - μ[fun ω => f (lab (Y.mark ω)) (Y.B 1 ω) | Y.F s]) ω)⟫ ∂μ =
      ∫ ω, (fun p => ⟪Φ p, act M (Φ p)⟫) ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω) ∂μ :=
    integral_congr_ae (h3.mono fun ω hω => by simp only [hω])
  have hm : Measurable fun ω => ((Y.mark ω, Y.B s ω), (Y.B 1 - Y.B s) ω) := (hZ.mono (Y.F.le s) le_rfl).prodMk hd
  have hq : Measurable fun p => ⟪Φ p, act M (Φ p)⟫ := continuous_inner.measurable.comp (hΦ.prodMk ((act M).continuous.measurable.comp hΦ))
  rw [h4, ← integral_map hm.aemeasurable hq.aestronglyMeasurable, split_law Y h0 h1]
  have hint : Integrable (fun p => ⟪Φ p, act M (Φ p)⟫) (((coin r).prod (γ.map fun x => Real.sqrt s • x)).prod (γ.map fun x => Real.sqrt (1 - s) • x)) := by
    rw [← split_law Y h0 h1, integrable_map_measure hq.aestronglyMeasurable hm.aemeasurable]
    refine (ip_int hR (MemLp.act' hR M)).congr (h3.mono fun ω hω => ?_)
    simp only [Function.comp_apply, hω]
  rw [integral_prod _ hint, integral_prod _ hint.integral_prod_left, (coin_int _).2, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun l _ => ?_
  have hdev := (hf l).devL h0 h1
  rw [trace_second hdev, integral_prod _ (ip_int hdev (MemLp.act' hdev M)), integral_map hs0.aemeasurable]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have a1 : ∫ y, Ψ ((tag l, Real.sqrt s • x), y) ∂(γ.map fun x => Real.sqrt (1 - s) • x) = aver (f l) s x := by
      have m1 : AEStronglyMeasurable (fun y => Ψ ((tag l, Real.sqrt s • x), y)) (γ.map fun x => Real.sqrt (1 - s) • x) :=
        (hΨ.comp_measurable measurable_prodMk_left).aestronglyMeasurable
      rw [integral_map hs1.aemeasurable m1]
      simp only [Ψ, lab_tag, aver, mix]; rfl
    have m2 : AEStronglyMeasurable (fun y => ⟪Φ ((tag l, Real.sqrt s • x), y), act M (Φ ((tag l, Real.sqrt s • x), y))⟫) (γ.map fun x => Real.sqrt (1 - s) • x) :=
      (hq.comp measurable_prodMk_left).aestronglyMeasurable
    simp only
    rw [integral_map hs1.aemeasurable m2]
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    simp only [Φ, a1, dev]
    simp only [Ψ, lab_tag, mix]
  · exact (hq.stronglyMeasurable.integral_prod_right' (ν := γ.map fun x => Real.sqrt (1 - s) • x)).comp_measurable measurable_prodMk_left |>.aestronglyMeasurable

variable (Δ : Simplex r) (he : Even Δ f)
include he

theorem dev_even {s : ℝ} (i j l : Fin (r + 1)) (p : Ev r × Ev r) :
    dev (f (Equiv.swap i j l)) s (flip Δ i j p.1, flip Δ i j p.2) = flip Δ i j (dev (f l) s p) := by
  have h1 (x g : Ev r) : mix s (flip Δ i j x) (flip Δ i j g) = flip Δ i j (mix s x g) := by simp only [mix, map_add, map_smul]
  rw [dev, dev, h1, he, map_sub]
  congr 1
  rw [aver, aver, ← (flip_law Δ i j).integral_comp' (f := (flip Δ i j).toHomeomorph.toMeasurableEquiv)]
  have h2 : ∀ g, f (Equiv.swap i j l) (mix s (flip Δ i j p.1) ((flip Δ i j).toHomeomorph.toMeasurableEquiv g)) = flip Δ i j (f l (mix s p.1 g)) := fun g => by
    rw [← he, ← h1]; rfl
  simp_rw [h2]
  exact (flip Δ i j).toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm (((hf l).slice s p.1).integrable one_le_two)

/-- **The cost of a symmetric displacement on the straight schedule, at every price.** -/
theorem line_cost (hr : 0 < r) {b : ℝ} (hb : 0 ≤ b) (h0 : ((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, ‖f l z‖ ^ 2 ∂(stdGaussian (Ev r)) ≤ b * r)
    (h1 : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → ((r:ℝ) + 1)⁻¹ * ∑ l, spread (f l) s ≤ b * r * (1 - s)) :
    Y.cost P (fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) ≤ b * budget (line r) P := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine cost_dom Y P (line_L Y hf) hb (fun M hM => ?_) fun M hM s hs0 hs1 => ?_
  · have h2 := family_scalar Δ hr (X := f) (fun l => (hf l).memLp) (τ := fun i j => flip Δ i j) (flip_law Δ) (fun i j l a => he i j l a) M
    have h3 : (M * second μ fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)).trace = ((r:ℝ) + 1)⁻¹ * ∑ l, (M * second (stdGaussian (Ev r)) (f l)).trace := by
      rw [trace_second (line_L Y hf)]
      have := mean_last Y line_zero (f := fun l z => ⟪f l z, act M (f l z)⟫) (fun l => ((hf l).1.inner ((act M).continuous.comp (hf l).1)).measurable)
        fun l => ip_int (hf l).memLp (MemLp.act' (hf l).memLp M)
      rw [this.2, smul_eq_mul]
      congr 1
      exact Finset.sum_congr rfl fun l _ => (trace_second (hf l).memLp M).symm
    rw [h3, h2, Matrix.mul_one]
    calc ((r:ℝ) + 1)⁻¹ * (M.trace * ((∑ l, ∫ z, ‖f l z‖ ^ 2 ∂(stdGaussian (Ev r))) / r)) =
        M.trace / r * (((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, ‖f l z‖ ^ 2 ∂(stdGaussian (Ev r))) := by ring
      _ ≤ M.trace / r * (b * r) := mul_le_mul_of_nonneg_left h0 (div_nonneg hM.trace_nonneg hr'.le)
      _ = b * M.trace := by field_simp
  · have h2 := family_scalar Δ hr (X := fun l => dev (f l) s) (fun l => (hf l).devL hs0 hs1) (τ := fun i j => Prod.map (flip Δ i j) (flip Δ i j))
      (fun i j => (flip_law Δ i j).prod (flip_law Δ i j)) (fun i j l a => dev_even hf Δ he i j l a) M
    rw [line_res Y hf hs0 hs1 M, h2]
    have e : (M * (1 - (line r).S s)).trace = M.trace * (1 - s) := by
      have : (1 : Mt r) - (line r).S s = (1 - s) • 1 := by simp only [line, sub_smul, one_smul]
      rw [this, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rw [e]
    calc ((r:ℝ) + 1)⁻¹ * (M.trace * ((∑ l, spread (f l) s) / r)) = M.trace / r * (((r:ℝ) + 1)⁻¹ * ∑ l, spread (f l) s) := by ring
      _ ≤ M.trace / r * (b * r * (1 - s)) := mul_le_mul_of_nonneg_left (h1 s hs0 hs1) (div_nonneg hM.trace_nonneg hr'.le)
      _ = b * (M.trace * (1 - s)) := by field_simp
end Flow
end Multi
#print axioms Multi.line_cost
#print axioms Multi.line_res
