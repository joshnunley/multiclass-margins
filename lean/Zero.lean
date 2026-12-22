import Line
/-! At nonnegative margins the displacement to the nearest point is optimal for every price on the
straight schedule, so both thresholds equal the mean squared distance. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

section Firm
variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {X : A → Ev r}

/-- The mean square around the mean is half the mean square of a difference of two copies. -/
theorem var_double (hX : MemLp X 2 ν) :
    ∫ a, ‖X a - ∫ b, X b ∂ν‖ ^ 2 ∂ν = 2⁻¹ * ∫ p, ‖X p.1 - X p.2‖ ^ 2 ∂(ν.prod ν) := by
  set m := ∫ b, X b ∂ν with hm
  have hi := hX.integrable one_le_two
  have hc : MemLp (fun a => X a - m) 2 ν := hX.sub (memLp_const m)
  have h0 : ∫ a, (X a - m) ∂ν = 0 := by rw [integral_sub hi (integrable_const _)]; simp [hm]
  have e (p : A × A) : ‖X p.1 - X p.2‖ ^ 2 = (‖X p.1 - m‖ ^ 2 + ‖X p.2 - m‖ ^ 2) - 2 * ⟪X p.1 - m, X p.2 - m⟫ := by
    have : X p.1 - X p.2 = (X p.1 - m) - (X p.2 - m) := by abel
    rw [this, norm_sub_sq_real]; ring
  have i1 : Integrable (fun p : A × A => ‖X p.1 - m‖ ^ 2) (ν.prod ν) := hc.integrable_norm_pow'.comp_fst _
  have i2 : Integrable (fun p : A × A => ‖X p.2 - m‖ ^ 2) (ν.prod ν) := hc.integrable_norm_pow'.comp_snd _
  have i3 : Integrable (fun p : A × A => ⟪X p.1 - m, X p.2 - m⟫) (ν.prod ν) := ip_int (hc.comp_fst _) (hc.comp_snd _)
  have a1 : ∫ p, ‖X p.1 - X p.2‖ ^ 2 ∂(ν.prod ν) = ∫ p : A × A, (‖X p.1 - m‖ ^ 2 + ‖X p.2 - m‖ ^ 2) ∂(ν.prod ν) -
      ∫ p : A × A, 2 * ⟪X p.1 - m, X p.2 - m⟫ ∂(ν.prod ν) := by
    simp_rw [e]; exact integral_sub (i1.add i2) (i3.const_mul 2)
  have a2 : ∫ p : A × A, ⟪X p.1 - m, X p.2 - m⟫ ∂(ν.prod ν) = 0 := by
    rw [integral_prod _ i3]
    simp only
    simp_rw [integral_inner (hc.integrable one_le_two), h0, inner_zero_right, integral_zero]
  rw [a1, integral_const_mul, a2, integral_add i1 i2, integral_fun_fst (fun a => ‖X a - m‖ ^ 2), integral_fun_snd (fun a => ‖X a - m‖ ^ 2)]
  simp; ring

/-- A firmly monotone function of a vector varies at most as much as its correlation with the vector. -/
theorem var_firm (hX : MemLp X 2 ν) {W : A → Ev r} (hW : MemLp W 2 ν) (h0 : ∫ a, W a ∂ν = 0)
    (h : ∀ a b, ‖X a - X b‖ ^ 2 ≤ -⟪X a - X b, W a - W b⟫) : ∫ a, ‖X a - ∫ b, X b ∂ν‖ ^ 2 ∂ν ≤ -∫ a, ⟪X a, W a⟫ ∂ν := by
  rw [var_double hX]
  have i1 : Integrable (fun p : A × A => ⟪X p.1, W p.1⟫) (ν.prod ν) := ip_int (hX.comp_fst _) (hW.comp_fst _)
  have i2 : Integrable (fun p : A × A => ⟪X p.2, W p.2⟫) (ν.prod ν) := ip_int (hX.comp_snd _) (hW.comp_snd _)
  have i3 : Integrable (fun p : A × A => ⟪X p.1, W p.2⟫) (ν.prod ν) := ip_int (hX.comp_fst _) (hW.comp_snd _)
  have i4 : Integrable (fun p : A × A => ⟪X p.2, W p.1⟫) (ν.prod ν) := ip_int (hX.comp_snd _) (hW.comp_fst _)
  have hd : MemLp (fun p : A × A => X p.1 - X p.2) 2 (ν.prod ν) := (hX.comp_fst _).sub (hX.comp_snd _)
  have h1 : ∫ p, ‖X p.1 - X p.2‖ ^ 2 ∂(ν.prod ν) ≤
      ∫ p : A × A, ((⟪X p.1, W p.2⟫ + ⟪X p.2, W p.1⟫) - (⟪X p.1, W p.1⟫ + ⟪X p.2, W p.2⟫)) ∂(ν.prod ν) := by
    refine integral_mono hd.integrable_norm_pow' ((i3.add i4).sub (i1.add i2)) fun p => (h p.1 p.2).trans (le_of_eq ?_)
    rw [inner_sub_left, inner_sub_right, inner_sub_right]; ring
  have a3 : ∫ p : A × A, ⟪X p.1, W p.2⟫ ∂(ν.prod ν) = 0 := by
    rw [integral_prod _ i3]; simp only
    simp_rw [integral_inner (hW.integrable one_le_two), h0, inner_zero_right, integral_zero]
  have a4 : ∫ p : A × A, ⟪X p.2, W p.1⟫ ∂(ν.prod ν) = 0 := by
    rw [integral_prod_symm _ i4]; simp only
    simp_rw [integral_inner (hW.integrable one_le_two), h0, inner_zero_right, integral_zero]
  have a5 : ∫ p : A × A, ((⟪X p.1, W p.2⟫ + ⟪X p.2, W p.1⟫) - (⟪X p.1, W p.1⟫ + ⟪X p.2, W p.2⟫)) ∂(ν.prod ν) =
      -(2 * ∫ a, ⟪X a, W a⟫ ∂ν) := by
    have b1 := integral_sub (i3.add i4) (i1.add i2)
    simp only [Pi.add_apply] at b1
    rw [b1, integral_add i3 i4, integral_add i1 i2, a3, a4, integral_fun_fst (fun a => ⟪X a, W a⟫), integral_fun_snd (fun a => ⟪X a, W a⟫)]
    simp; ring
  rw [a5] at h1; linarith
end Firm

variable (Δ : Simplex r)

theorem push_firm (t : ℝ) (l : Fin (r + 1)) (x y : Ev r) : ‖Δ.push t l x - Δ.push t l y‖ ^ 2 ≤ -⟪Δ.push t l x - Δ.push t l y, x - y⟫ := by
  have h := (Δ.nearest t l).pair x y
  rw [Δ.nearest_R, Δ.nearest_R] at h
  have e : (Δ.nearest t l).P x - (Δ.nearest t l).P y = (x - y) + (Δ.push t l x - Δ.push t l y) := by
    show Δ.near t l x - Δ.near t l y = _
    simp only [Simplex.near]; abel
  rw [e, inner_add_right, real_inner_self_eq_norm_sq] at h
  linarith

/-- The rotated partner of `mix`. -/
def comix (s : ℝ) (x g : Ev r) : Ev r := -Real.sqrt (1 - s) • x + Real.sqrt s • g

theorem mix_rot {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Ev r × Ev r → F}
    (hf : AEStronglyMeasurable f ((stdGaussian (Ev r)).prod (stdGaussian (Ev r)))) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∫ p : Ev r × Ev r, f (mix s p.1 p.2, comix s p.1 p.2) ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) =
      ∫ p, f p ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) := by
  rw [← rotate_int hf (Real.arccos (Real.sqrt s))]
  have hc : Real.cos (Real.arccos (Real.sqrt s)) = Real.sqrt s :=
    Real.cos_arccos (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr h1)
  have hs : Real.sin (Real.arccos (Real.sqrt s)) = Real.sqrt (1 - s) := by rw [Real.sin_arccos, Real.sq_sqrt h0]
  simp only [arc, vel, hc, hs, mix, comix]

theorem mix_back {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (x g : Ev r) :
    g = Real.sqrt (1 - s) • mix s x g + Real.sqrt s • comix s x g := by
  have a1 := Real.mul_self_sqrt h0
  have a2 := Real.mul_self_sqrt (sub_nonneg.mpr h1)
  have : Real.sqrt (1 - s) • mix s x g + Real.sqrt s • comix s x g = (Real.sqrt (1 - s) * Real.sqrt (1 - s) + Real.sqrt s * Real.sqrt s) • g := by
    simp only [mix, comix]; module
  rw [this, a1, a2, sub_add_cancel, one_smul]

/-- The correlation of a displacement with the last part of the Gaussian vector. -/
theorem last_corr {f : Ev r → Ev r} (hf : Tame f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    ∫ p : Ev r × Ev r, ⟪f (mix s p.1 p.2), Real.sqrt (1 - s) • p.2⟫ ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) =
      (1 - s) * ∫ z, ⟪f z, z⟫ ∂(stdGaussian (Ev r)) := by
  set γ := stdGaussian (Ev r)
  have i1 : Integrable (fun p : Ev r × Ev r => ⟪f p.1, p.1⟫) (γ.prod γ) := ip_int (hf.memLp.comp_fst _) fst_L
  have i2 : Integrable (fun p : Ev r × Ev r => ⟪f p.1, p.2⟫) (γ.prod γ) := ip_int (hf.memLp.comp_fst _) snd_L
  let F (p : Ev r × Ev r) : ℝ := (1 - s) * ⟪f p.1, p.1⟫ + Real.sqrt (1 - s) * Real.sqrt s * ⟪f p.1, p.2⟫
  have hF : Integrable F (γ.prod γ) := (i1.const_mul _).add (i2.const_mul _)
  have e (p : Ev r × Ev r) : ⟪f (mix s p.1 p.2), Real.sqrt (1 - s) • p.2⟫ = F (mix s p.1 p.2, comix s p.1 p.2) := by
    conv_lhs => rw [mix_back h0 h1 p.1 p.2]
    simp only [F]
    rw [real_inner_smul_right, inner_add_right, real_inner_smul_right, real_inner_smul_right, mul_add, ← mul_assoc, ← mul_assoc,
      Real.mul_self_sqrt (sub_nonneg.mpr h1), ← mix_back h0 h1]
  simp_rw [e]
  rw [mix_rot hF.aestronglyMeasurable h0 h1]
  have h2 : ∫ p : Ev r × Ev r, ⟪f p.1, p.2⟫ ∂(γ.prod γ) = 0 := by
    rw [integral_prod _ i2]
    simp only [γ, inner_mean, integral_zero]
  show ∫ p : Ev r × Ev r, ((1 - s) * ⟪f p.1, p.1⟫ + Real.sqrt (1 - s) * Real.sqrt s * ⟪f p.1, p.2⟫) ∂(γ.prod γ) = _
  rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul, h2, mul_zero, add_zero,
    integral_fun_fst (fun a => ⟪f a, a⟫)]
  simp

/-- The residual of the nearest point displacement is controlled by its correlation with the vector. -/
theorem push_spread (t : ℝ) (l : Fin (r + 1)) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    spread (Δ.push t l) s ≤ (1 - s) * -∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r)) := by
  set γ := stdGaussian (Ev r)
  have hf := push_tame Δ t l
  have hG : MemLp (fun g : Ev r => Real.sqrt (1 - s) • g) 2 γ := by
    have h : MemLp (Real.sqrt (1 - s) • (id : Ev r → Ev r)) 2 γ := (IsGaussian.memLp_two_id (μ := γ)).const_smul _
    exact h
  have hz : ∫ g, Real.sqrt (1 - s) • g ∂γ = 0 := by
    rw [integral_smul]; have : ∫ x : Ev r, x ∂γ = 0 := integral_id_stdGaussian
    rw [this, smul_zero]
  have hS : MemLp (fun p : Ev r × Ev r => Real.sqrt (1 - s) • p.2) 2 (γ.prod γ) := by
    have h : MemLp (Real.sqrt (1 - s) • fun p : Ev r × Ev r => p.2) 2 (γ.prod γ) := snd_L.const_smul _
    exact h
  have i1 : Integrable (fun p : Ev r × Ev r => ⟪Δ.push t l (mix s p.1 p.2), Real.sqrt (1 - s) • p.2⟫) (γ.prod γ) :=
    ip_int (hf.mixL h0 h1) hS
  have i0 := (hf.devL h0 h1).integrable_norm_pow'
  rw [mul_neg, ← last_corr hf h0 h1, spread, integral_prod _ i0, integral_prod _ i1, ← integral_neg]
  refine integral_mono i0.integral_prod_left i1.integral_prod_left.neg fun x => ?_
  refine var_firm (hf.slice s x) hG hz fun a b => ?_
  have e : Real.sqrt (1 - s) • a - Real.sqrt (1 - s) • b = mix s x a - mix s x b := by simp only [mix]; abel
  rw [e]; exact push_firm Δ t l _ _

/-- The correlation constant `h(t)`. -/
def corr (t : ℝ) : ℝ := (r:ℝ)⁻¹ * (((r:ℝ) + 1)⁻¹ * ∑ l, -∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r)))

theorem push_corr_int (t : ℝ) (l : Fin (r + 1)) : Integrable (fun z => ⟪Δ.push t l z, z⟫) (stdGaussian (Ev r)) :=
  ip_int (push_tame Δ t l).memLp IsGaussian.memLp_two_id

theorem lift_int (t : ℝ) (l : Fin (r + 1)) : Integrable (fun z => Δ.lift t l z) (stdGaussian (Ev r)) := by
  have h : (fun z => Δ.lift t l z) = fun z => ⟪Δ.push t l z, Δ.v l⟫ := funext fun z => (Δ.push_vertex z).symm
  rw [h]; exact ((push_tame Δ t l).memLp.integrable one_le_two).inner_const _

/-- The mean raise of the correct score. -/
def raise (t : ℝ) : ℝ := (r:ℝ)⁻¹ * (((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, Δ.lift t l z ∂(stdGaussian (Ev r)))

theorem raise_nonneg (t : ℝ) : 0 ≤ raise Δ t :=
  mul_nonneg (by positivity) (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => integral_nonneg fun z => Δ.lift_nonneg z))

/-- **The two constants differ by the margin times the mean raise.** -/
theorem base_corr (t : ℝ) : base Δ t = corr Δ t + t * raise Δ t := by
  have h (l : Fin (r + 1)) : ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r)) =
      -∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r)) + t * ∫ z, Δ.lift t l z ∂(stdGaussian (Ev r)) := by
    simp_rw [Δ.push_norm]
    rw [integral_sub ((lift_int Δ t l).const_mul t) (push_corr_int Δ t l), integral_const_mul]; ring
  rw [base_eq, corr, raise]
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum]; ring

/-- **The straight schedule**: at every price its normalized cost is at most `max (c t) (h t)`. -/
theorem line_price (hr : 0 < r) {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow (line r) (coin r) μ) (P : Price r)
    (t : ℝ) : Y.cost P (fun ω => move Δ t (Y.mark ω, Y.B 1 ω)) ≤ max (base Δ t) (corr Δ t) * budget (line r) P := by
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  refine line_cost Y P (fun l => push_tame Δ t l) Δ (push_even Δ t) hr ((base_pos Δ hr t).le.trans (le_max_left _ _)) ?_ fun s h0 h1 => ?_
  · refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (le_max_left _ (corr Δ t)) hr'.le)
    rw [base_eq]; field_simp
  · have h2 := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => push_spread Δ t l h0 h1
    rw [← Finset.mul_sum] at h2
    calc ((r:ℝ) + 1)⁻¹ * ∑ l, spread (Δ.push t l) s ≤ ((r:ℝ) + 1)⁻¹ * ((1 - s) * ∑ l, -∫ z, ⟪Δ.push t l z, z⟫ ∂(stdGaussian (Ev r))) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = corr Δ t * r * (1 - s) := by rw [corr]; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hr'.le) (sub_nonneg.mpr h1)

/-- The straight schedule as a plan. -/
def straight (r : ℕ) : Plan r := ⟨line r, line_zero⟩

variable (hr : 0 < r) (Z : Paths r)

/-- Its process. -/
def Paths.main : Flow (line r) (coin r) (Z.μ (straight r)) := Z.flow (straight r)

theorem res_le_of_line {t b : ℝ} (hb : 0 ≤ b) (D : Price r → Z.Ω (straight r) → Ev r)
    (h : ∀ P : Price r, Meets Z.main Δ t (D P) ∧ Z.main.cost P (D P) ≤ b * budget (line r) P) : deltaRes Δ hr Z t ≤ b := by
  have h1 : (resGame Δ hr Z).root t ≤ Real.sqrt b := by
    refine ((resGame Δ hr Z).le_worst (straight r) t).trans (ciSup_le fun P => ?_)
    obtain ⟨h2, h3⟩ := h P
    refine ((trial Z.main P Δ hr).entry ⟨_, h2, rfl⟩).trans ?_
    have hV := budget_pos (C := line r) P hr
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hV), ← Real.sqrt_mul hb]
    exact Real.sqrt_le_sqrt h3
  have h2 := pow_le_pow_left₀ ((resGame Δ hr Z).pos t).le h1 2
  rwa [Real.sq_sqrt hb] at h2

theorem res_le_max (t : ℝ) : deltaRes Δ hr Z t ≤ max (base Δ t) (corr Δ t) :=
  res_le_of_line Δ hr Z ((base_pos Δ hr t).le.trans (le_max_left _ _)) _ fun P => ⟨meets_move _ Δ t, line_price Δ hr _ P t⟩

/-- **Theorem 1 at nonnegative margins**, restricted threshold: `δ_res(t) = c(t)`. -/
theorem res_eq_base {t : ℝ} (ht : 0 ≤ t) : deltaRes Δ hr Z t = base Δ t := by
  refine le_antisymm ((res_le_max Δ hr Z t).trans (max_le le_rfl ?_)) (base_le_res Δ hr Z t)
  rw [base_corr]; exact le_add_of_nonneg_right (mul_nonneg ht (raise_nonneg Δ t))
end Multi
#print axioms Multi.res_eq_base
#print axioms Multi.res_le_max
