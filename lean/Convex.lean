import Zero
/-! The mean square of the prediction of a function of a Gaussian vector is a convex function of the
observed variance. Hence smoothing a function cannot increase its normalized residual. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- Maps that do not increase distances. -/
def Short (f : Ev r → Ev r) : Prop := ∀ x y, ‖f x - f y‖ ≤ ‖x - y‖

theorem push_short (Δ : Simplex r) (t : ℝ) (l : Fin (r + 1)) : Short (Δ.push t l) := fun x y => Δ.push_lip x y

variable {f : Ev r → Ev r}

theorem Short.cont (hf : Short f) : Continuous f :=
  (LipschitzWith.of_dist_le_mul (K := 1) fun x y => by rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul]; exact hf x y).continuous

theorem Short.size (hf : Short f) (x : Ev r) : ‖f x‖ ≤ ‖x‖ + ‖f 0‖ := by
  have h := norm_le_norm_add_norm_sub' (f x) (f 0)
  have h2 := hf x 0
  rw [sub_zero] at h2; linarith

theorem Short.tame (hf : Short f) : Tame f := ⟨hf.cont, 1, ‖f 0‖, zero_le_one, norm_nonneg _, fun x => by rw [one_mul]; exact hf.size x⟩

theorem Short.one (hf : Short f) (y : Ev r) (b : ℝ) : MemLp (fun x : Ev r => f (y + b • x)) 2 (stdGaussian (Ev r)) := by
  have h1 : MemLp (fun x : Ev r => ‖y‖ + ‖f 0‖ + |b| * ‖x‖) 2 (stdGaussian (Ev r)) :=
    (memLp_const (‖y‖ + ‖f 0‖)).add ((IsGaussian.memLp_two_id (μ := stdGaussian (Ev r))).norm.const_mul |b|)
  refine h1.mono (hf.cont.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun x => (hf.size _).trans (le_trans ?_ (le_abs_self _)))
  have := norm_add_le y (b • x)
  rw [norm_smul, Real.norm_eq_abs] at this; linarith

theorem Short.two (hf : Short f) (y : Ev r) (a b : ℝ) :
    MemLp (fun p : Ev r × Ev r => f (y + (a • p.1 + b • p.2))) 2 ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) := by
  have h1 : MemLp (fun p : Ev r × Ev r => ‖y‖ + ‖f 0‖ + (|a| * ‖p.1‖ + |b| * ‖p.2‖)) 2 ((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) :=
    (memLp_const (‖y‖ + ‖f 0‖)).add ((fst_L.norm.const_mul |a|).add (snd_L.norm.const_mul |b|))
  refine h1.mono (hf.cont.comp (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun p => (hf.size _).trans (le_trans ?_ (le_abs_self _)))
  have h2 := norm_add_le y (a • p.1 + b • p.2)
  have h3 := norm_add_le (a • p.1) (b • p.2)
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs] at h3; linarith

/-- A combination of two independent Gaussian vectors is a multiple of one. -/
theorem two_law {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] {h : Ev r → F} (hh : Continuous h) {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (e : a ^ 2 + b ^ 2 = c ^ 2) : ∫ p : Ev r × Ev r, h (a • p.1 + b • p.2) ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) = ∫ z, h (c • z) ∂(stdGaussian (Ev r)) := by
  rcases hc.eq_or_lt with rfl | hc
  · have ha0 : a = 0 := by nlinarith
    have hb0 : b = 0 := by nlinarith
    subst ha0 hb0; simp
  · have h0 : 0 ≤ (a / c) ^ 2 := sq_nonneg _
    have e1 : 1 - (a / c) ^ 2 = (b / c) ^ 2 := by field_simp; linarith
    have h1 : (a / c) ^ 2 ≤ 1 := by have := sq_nonneg (b / c); linarith
    have := mix_rot (r := r) (f := fun p : Ev r × Ev r => h (c • p.1)) (hh.comp (by fun_prop)).aestronglyMeasurable h0 h1
    rw [integral_fun_fst (fun z => h (c • z)), probReal_univ, one_smul] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [mix, e1, Real.sqrt_sq (div_nonneg ha hc.le), Real.sqrt_sq (div_nonneg hb hc.le), smul_add, smul_smul]
    rw [mul_div_cancel₀ _ hc.ne', mul_div_cancel₀ _ hc.ne']

/-- The mean over the part of the variance beyond `v`. -/
def heat (f : Ev r → Ev r) (v : ℝ) (y : Ev r) : Ev r := ∫ g, f (y + Real.sqrt (1 - v) • g) ∂(stdGaussian (Ev r))

theorem aver_heat (f : Ev r → Ev r) (s : ℝ) (x : Ev r) : aver f s x = heat f s (Real.sqrt s • x) := rfl

theorem Short.heat (hf : Short f) (v : ℝ) : Short (heat f v) := fun x y => by
  rw [Multi.heat, Multi.heat, ← integral_sub ((hf.one x _).integrable one_le_two) ((hf.one y _).integrable one_le_two)]
  refine (norm_integral_le_of_norm_le_const (C := ‖x - y‖) (Eventually.of_forall fun g => ?_)).trans (by simp)
  have := hf (x + Real.sqrt (1 - v) • g) (y + Real.sqrt (1 - v) • g)
  rwa [add_sub_add_right_eq_sub] at this

theorem Short.heat_step (hf : Short f) {a δ : ℝ} (hδ : 0 ≤ δ) (h1 : a + δ ≤ 1) (y : Ev r) :
    ∫ x, Multi.heat f (a + δ) (y + Real.sqrt δ • x) ∂(stdGaussian (Ev r)) = Multi.heat f a y := by
  have h2 := two_law (h := fun u => f (y + u)) (hf.cont.comp (by fun_prop)) (Real.sqrt_nonneg δ) (Real.sqrt_nonneg (1 - (a + δ))) (Real.sqrt_nonneg (1 - a))
    (by rw [Real.sq_sqrt hδ, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)]; ring)
  rw [integral_prod _ ((hf.two y _ _).integrable one_le_two)] at h2
  rw [Multi.heat, ← h2]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp only [Multi.heat, add_assoc]

/-- The mean square of the prediction from the variance `v`. -/
def power (f : Ev r → Ev r) (v : ℝ) : ℝ := ∫ x, ‖heat f v (Real.sqrt v • x)‖ ^ 2 ∂(stdGaussian (Ev r))

section Efron
variable {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {K : A × A → Ev r}

theorem mean_sq_le {X : A → Ev r} (hX : MemLp X 2 ν) : ‖∫ a, X a ∂ν‖ ^ 2 ≤ ∫ a, ‖X a‖ ^ 2 ∂ν :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm X) 2).trans (sq_mean_le (hX.integrable one_le_two).norm hX.integrable_norm_pow')

/-- The two one-variable parts of a symmetric function of two independent variables are orthogonal. -/
theorem efron (hK : MemLp K 2 (ν.prod ν)) (hs : ∀ x y, K (x, y) = K (y, x)) :
    2 * ∫ x, ‖∫ y, K (x, y) ∂ν‖ ^ 2 ∂ν ≤ ∫ p, ‖K p‖ ^ 2 ∂(ν.prod ν) + ‖∫ p, K p ∂(ν.prod ν)‖ ^ 2 := by
  let k (x : A) : Ev r := ∫ y, K (x, y) ∂ν
  set m := ∫ p, K p ∂(ν.prod ν) with hm
  have hKi := hK.integrable one_le_two
  have hkm : AEStronglyMeasurable k ν := hKi.integral_prod_left.aestronglyMeasurable
  have hslice : ∀ᵐ x ∂ν, MemLp (fun y => K (x, y)) 2 ν := by
    filter_upwards [hK.integrable_norm_pow'.prod_right_ae, hK.aestronglyMeasurable.prodMk_left] with x h1 h2
    exact (memLp_two_iff_integrable_sq_norm h2).mpr h1
  have hk : MemLp k 2 ν := by
    refine (memLp_two_iff_integrable_sq_norm hkm).mpr ?_
    refine hK.integrable_norm_pow'.integral_prod_left.mono' (hkm.norm.pow 2) (hslice.mono fun x hx => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]; exact mean_sq_le hx
  have hmk : ∫ x, k x ∂ν = m := (integral_prod _ hKi).symm
  set e := ∫ x, ‖k x‖ ^ 2 ∂ν with he
  have k1 : MemLp (fun p : A × A => k p.1) 2 (ν.prod ν) := hk.comp_fst _
  have k2 : MemLp (fun p : A × A => k p.2) 2 (ν.prod ν) := hk.comp_snd _
  have c1 : ∫ p : A × A, ⟪K p, k p.1⟫ ∂(ν.prod ν) = e := by
    rw [integral_prod _ (ip_int hK k1)]
    refine integral_congr_ae (hslice.mono fun x hx => ?_)
    simp only
    simp_rw [real_inner_comm (k x)]
    rw [integral_inner (hx.integrable one_le_two), ← real_inner_self_eq_norm_sq]
  have c2 : ∫ p : A × A, ⟪K p, k p.2⟫ ∂(ν.prod ν) = e := by
    rw [← c1, ← integral_prod_swap]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [Prod.swap, hs p.2 p.1]
  have c3 : ∫ p : A × A, ⟪K p, m⟫ ∂(ν.prod ν) = ‖m‖ ^ 2 := by
    simp_rw [real_inner_comm m]
    rw [integral_inner hKi, ← hm, real_inner_self_eq_norm_sq]
  have c4 : ∫ p : A × A, ⟪k p.1, k p.2⟫ ∂(ν.prod ν) = ‖m‖ ^ 2 := by
    rw [integral_prod _ (ip_int k1 k2)]
    simp only
    simp_rw [integral_inner (hk.integrable one_le_two), hmk, real_inner_comm m]
    rw [integral_inner (hk.integrable one_le_two), hmk, real_inner_self_eq_norm_sq]
  have c5 : ∫ x, ⟪k x, m⟫ ∂ν = ‖m‖ ^ 2 := by
    simp_rw [real_inner_comm m]
    rw [integral_inner (hk.integrable one_le_two), hmk, real_inner_self_eq_norm_sq]
  have hW : MemLp (fun p : A × A => k p.1 + k p.2 - m) 2 (ν.prod ν) := (k1.add k2).sub (memLp_const m)
  have d1 : ∫ p : A × A, ⟪K p, k p.1 + k p.2 - m⟫ ∂(ν.prod ν) = 2 * e - ‖m‖ ^ 2 := by
    have z1 := integral_add (ip_int hK k1) (ip_int hK k2)
    have z2 := integral_sub ((ip_int hK k1).add (ip_int hK k2)) (ip_int hK (memLp_const m))
    simp only [Pi.add_apply] at z1 z2
    simp_rw [inner_sub_right, inner_add_right]
    rw [z2, z1, c1, c2, c3]; ring
  have d2 : ∫ p : A × A, ‖k p.1 + k p.2 - m‖ ^ 2 ∂(ν.prod ν) = 2 * e - ‖m‖ ^ 2 := by
    have i1 := k1.integrable_norm_pow'
    have i2 := k2.integrable_norm_pow'
    have i3 := (ip_int k1 k2).const_mul 2
    have i4 := (ip_int k1 (memLp_const m)).const_mul 2
    have i5 := (ip_int k2 (memLp_const m)).const_mul 2
    have i6 : Integrable (fun _ : A × A => ‖m‖ ^ 2) (ν.prod ν) := integrable_const _
    have z1 := integral_add i1 i2
    have z2 := integral_add (i1.add i2) i3
    have z3 := integral_sub ((i1.add i2).add i3) i4
    have z4 := integral_sub (((i1.add i2).add i3).sub i4) i5
    have z5 := integral_add ((((i1.add i2).add i3).sub i4).sub i5) i6
    simp only [Pi.add_apply, Pi.sub_apply] at z1 z2 z3 z4 z5
    have h (p : A × A) : ‖k p.1 + k p.2 - m‖ ^ 2 = ‖k p.1‖ ^ 2 + ‖k p.2‖ ^ 2 + 2 * ⟪k p.1, k p.2⟫ - 2 * ⟪k p.1, m⟫ - 2 * ⟪k p.2, m⟫ + ‖m‖ ^ 2 := by
      rw [norm_sub_sq_real, norm_add_sq_real, inner_add_left]; ring
    simp_rw [h]
    rw [z5, z4, z3, z2, z1, integral_const_mul, integral_const_mul, integral_const_mul, c4, integral_fun_fst (fun a => ‖k a‖ ^ 2),
      integral_fun_snd (fun a => ‖k a‖ ^ 2), integral_fun_fst (fun a => ⟪k a, m⟫), integral_fun_snd (fun a => ⟪k a, m⟫), c5]
    simp only [probReal_univ, one_smul, integral_const]
    rw [← he]; ring
  have d3 : 2 * ∫ p : A × A, ⟪K p, k p.1 + k p.2 - m⟫ ∂(ν.prod ν) - ∫ p : A × A, ‖k p.1 + k p.2 - m‖ ^ 2 ∂(ν.prod ν) ≤ ∫ p, ‖K p‖ ^ 2 ∂(ν.prod ν) := by
    have z := integral_sub ((ip_int hK hW).const_mul 2) hW.integrable_norm_pow'
    rw [← integral_const_mul]
    refine le_trans (le_of_eq z.symm) (integral_mono (((ip_int hK hW).const_mul 2).sub hW.integrable_norm_pow') hK.integrable_norm_pow' fun p => ?_)
    have h5 := norm_sub_sq_real (K p) (k p.1 + k p.2 - m)
    have h6 := sq_nonneg ‖K p - (k p.1 + k p.2 - m)‖
    simp only at h5 h6 ⊢
    linarith
  rw [d1, d2] at d3
  show 2 * e ≤ _
  linarith
end Efron

/-- **Midpoint convexity.** -/
theorem Short.midpoint (hf : Short f) {a δ : ℝ} (ha : 0 ≤ a) (hδ : 0 ≤ δ) (h1 : a + 2 * δ ≤ 1) :
    2 * power f (a + δ) ≤ power f (a + 2 * δ) + power f a := by
  set γ := stdGaussian (Ev r)
  have s2 (v : ℝ) : Short (Multi.heat f v) := hf.heat v
  have key (x : Ev r) : 2 * ∫ u, ‖Multi.heat f (a + δ) (Real.sqrt a • x + Real.sqrt δ • u)‖ ^ 2 ∂γ ≤
      ∫ z, ‖Multi.heat f (a + 2 * δ) (Real.sqrt a • x + Real.sqrt (2 * δ) • z)‖ ^ 2 ∂γ + ‖Multi.heat f a (Real.sqrt a • x)‖ ^ 2 := by
    have hK := (s2 (a + 2 * δ)).two (Real.sqrt a • x) (Real.sqrt δ) (Real.sqrt δ)
    have h2 := efron hK fun u w => by simp only [add_comm]
    have e1 (u : Ev r) : ∫ w, Multi.heat f (a + 2 * δ) (Real.sqrt a • x + (Real.sqrt δ • u + Real.sqrt δ • w)) ∂γ =
        Multi.heat f (a + δ) (Real.sqrt a • x + Real.sqrt δ • u) := by
      rw [← hf.heat_step hδ (by linarith : a + δ + δ ≤ 1)]
      simp only [← add_assoc]; rw [show a + 2 * δ = a + δ + δ by ring]
    have e2 : ∫ p : Ev r × Ev r, Multi.heat f (a + 2 * δ) (Real.sqrt a • x + (Real.sqrt δ • p.1 + Real.sqrt δ • p.2)) ∂(γ.prod γ) = Multi.heat f a (Real.sqrt a • x) := by
      rw [integral_prod _ (hK.integrable one_le_two)]
      refine (integral_congr_ae (Eventually.of_forall fun u => e1 u)).trans ?_
      exact hf.heat_step hδ (by linarith) _
    have e3 := two_law (h := fun u => ‖Multi.heat f (a + 2 * δ) (Real.sqrt a • x + u)‖ ^ 2) (((s2 _).cont.comp (by fun_prop)).norm.pow 2)
      (Real.sqrt_nonneg δ) (Real.sqrt_nonneg δ) (Real.sqrt_nonneg (2 * δ)) (by rw [Real.sq_sqrt hδ, Real.sq_sqrt (by linarith)]; ring)
    have e4 : ∫ u, ‖∫ w, Multi.heat f (a + 2 * δ) (Real.sqrt a • x + (Real.sqrt δ • u + Real.sqrt δ • w)) ∂γ‖ ^ 2 ∂γ =
        ∫ u, ‖Multi.heat f (a + δ) (Real.sqrt a • x + Real.sqrt δ • u)‖ ^ 2 ∂γ := integral_congr_ae (Eventually.of_forall fun u => by simp only [e1])
    rw [e2, e3] at h2
    exact e4 ▸ h2
  have i (v b : ℝ) : Integrable (fun p : Ev r × Ev r => ‖Multi.heat f v (Real.sqrt a • p.1 + Real.sqrt b • p.2)‖ ^ 2) (γ.prod γ) := by
    have := ((s2 v).two 0 (Real.sqrt a) (Real.sqrt b)).integrable_norm_pow'
    exact this.congr (Eventually.of_forall fun p => by simp only [zero_add])
  have j (v b : ℝ) (hb : 0 ≤ b) : ∫ x, ∫ u, ‖Multi.heat f v (Real.sqrt a • x + Real.sqrt b • u)‖ ^ 2 ∂γ ∂γ = ∫ z, ‖Multi.heat f v (Real.sqrt (a + b) • z)‖ ^ 2 ∂γ := by
    rw [← two_law (h := fun u => ‖Multi.heat f v u‖ ^ 2) ((s2 v).cont.norm.pow 2) (Real.sqrt_nonneg a) (Real.sqrt_nonneg b) (Real.sqrt_nonneg (a + b))
      (by rw [Real.sq_sqrt ha, Real.sq_sqrt hb, Real.sq_sqrt (by linarith)]), integral_prod _ (i v b)]
  have i3 : Integrable (fun x => ‖Multi.heat f a (Real.sqrt a • x)‖ ^ 2) γ := by
    have := ((s2 a).one 0 (Real.sqrt a)).integrable_norm_pow'
    exact this.congr (Eventually.of_forall fun p => by simp only [zero_add])
  have h2 := integral_mono ((i (a + δ) δ).integral_prod_left.const_mul 2) ((i (a + 2 * δ) (2 * δ)).integral_prod_left.add i3) key
  have h3 := integral_add (i (a + 2 * δ) (2 * δ)).integral_prod_left i3
  simp only [Pi.add_apply] at h2 h3
  rw [h3, integral_const_mul, j _ _ hδ, j _ _ (by linarith)] at h2
  exact h2

theorem Short.heat_cont (hf : Short f) (x : Ev r) : ContinuousOn (fun v => Multi.heat f v (Real.sqrt v • x)) (Icc 0 1) := by
  refine continuousOn_of_dominated (bound := fun g => ‖x‖ + ‖g‖ + ‖f 0‖) (fun v _ => (hf.cont.comp (by fun_prop)).aestronglyMeasurable)
    (fun v hv => Eventually.of_forall fun g => ?_) ((((integrable_const _).add id_int.norm)).add (integrable_const _)) (Eventually.of_forall fun g => ?_)
  · exact (hf.size _).trans (add_le_add (mix_le hv.1 hv.2 x g) le_rfl)
  · exact (hf.cont.comp (((Real.continuous_sqrt.smul continuous_const)).add ((Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).smul continuous_const))).continuousOn

theorem Short.heat_size (hf : Short f) {v : ℝ} (h0 : 0 ≤ v) (h1 : v ≤ 1) (x : Ev r) :
    ‖Multi.heat f v (Real.sqrt v • x)‖ ≤ ‖x‖ + (∫ g : Ev r, ‖g‖ ∂(stdGaussian (Ev r)) + ‖f 0‖) := by
  have hi : Integrable (fun g : Ev r => ‖x‖ + ‖g‖ + ‖f 0‖) (stdGaussian (Ev r)) := ((integrable_const _).add id_int.norm).add (integrable_const _)
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun g => (hf.size _).trans (add_le_add (mix_le h0 h1 x g) le_rfl))).trans (le_of_eq ?_)
  have z1 := integral_add (μ := stdGaussian (Ev r)) (integrable_const ‖x‖) (id_int (E := Ev r)).norm
  have z2 := integral_add (μ := stdGaussian (Ev r)) ((integrable_const ‖x‖).add (id_int (E := Ev r)).norm) (integrable_const ‖f 0‖)
  simp only [Pi.add_apply] at z1 z2
  rw [z2, z1]
  simp only [integral_const, probReal_univ, one_smul]; ring

theorem Short.power_cont (hf : Short f) : ContinuousOn (power f) (Icc 0 1) := by
  have hb : MemLp (fun x : Ev r => ‖x‖ + (∫ g : Ev r, ‖g‖ ∂(stdGaussian (Ev r)) + ‖f 0‖)) 2 (stdGaussian (Ev r)) :=
    (IsGaussian.memLp_two_id (μ := stdGaussian (Ev r))).norm.add (memLp_const _)
  refine continuousOn_of_dominated (fun v _ => (((hf.heat v).cont.comp (by fun_prop)).norm.pow 2).aestronglyMeasurable)
    (fun v hv => Eventually.of_forall fun x => ?_) hb.integrable_norm_pow' (Eventually.of_forall fun x => (hf.heat_cont x).norm.pow 2)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (norm_nonneg _) ((hf.heat_size hv.1 hv.2 x).trans (le_abs_self _)) 2

/-- A continuous midpoint convex function lies below its chords. -/
theorem chord {T : ℝ → ℝ} (hc : ContinuousOn T (Icc 0 1)) (hm : ∀ a δ : ℝ, 0 ≤ a → 0 ≤ δ → a + 2 * δ ≤ 1 → 2 * T (a + δ) ≤ T (a + 2 * δ) + T a)
    {x y z : ℝ} (h0 : 0 ≤ x) (hxy : x ≤ y) (hyz : y < z) (h1 : z ≤ 1) : (T y - T x) * (z - y) ≤ (T z - T y) * (y - x) := by
  have hzx : 0 < z - x := by linarith
  let g (t : ℝ) : ℝ := T t - (T x + (T z - T x) / (z - x) * (t - x))
  have gx : g x = 0 := by simp only [g, sub_self, mul_zero, add_zero]
  have gz : g z = 0 := by simp only [g]; rw [div_mul_cancel₀ _ hzx.ne']; ring
  have hgc : ContinuousOn g (Icc x z) := (hc.mono (Icc_subset_Icc h0 h1)).sub (by fun_prop)
  suffices hs : g y ≤ 0 by
    have h2 : T y - T x ≤ (T z - T x) / (z - x) * (y - x) := by simp only [g] at hs; linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ hzx] at h2
    nlinarith
  by_contra! hy
  obtain ⟨m₀, hm0, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith : x ≤ z)) hgc
  have hM : 0 < g m₀ := hy.trans_le (hmax ⟨hxy, hyz.le⟩)
  have hS : IsCompact (Icc x z ∩ g ⁻¹' {g m₀}) := isCompact_Icc.of_isClosed_subset (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  obtain ⟨m, ⟨hm1, hm2⟩, hleast⟩ := hS.exists_isLeast ⟨m₀, hm0, rfl⟩
  have hm2 : g m = g m₀ := hm2
  have hmx : x < m := hm1.1.lt_of_ne fun h => by rw [← h, gx] at hm2; linarith
  have hmz : m < z := hm1.2.lt_of_ne fun h => by rw [h, gz] at hm2; linarith
  obtain ⟨δ, hδ, hd1, hd2⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ m - x ∧ δ ≤ z - m := ⟨min (m - x) (z - m), lt_min (by linarith) (by linarith), min_le_left _ _, min_le_right _ _⟩
  have a1 := hm (m - δ) δ (by linarith) hδ.le (by linarith)
  rw [show m - δ + δ = m by ring, show m - δ + 2 * δ = m + δ by ring] at a1
  have a2 : g (m + δ) ≤ g m₀ := hmax ⟨by linarith, by linarith⟩
  have a3 : g (m - δ) < g m₀ := (hmax (⟨by linarith, by linarith⟩ : m - δ ∈ Icc x z)).lt_of_ne fun h => by
    have := hleast ⟨(⟨by linarith, by linarith⟩ : m - δ ∈ Icc x z), h⟩
    linarith
  have a4 : 2 * g m ≤ g (m + δ) + g (m - δ) := by simp only [g]; nlinarith
  linarith

/-- The mean square splits into the prediction and the residual. -/
theorem spread_eq (hf : Short f) {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) : spread f s = power f 1 - power f s := by
  have hT := hf.tame
  have h2 : power f 1 = ∫ p : Ev r × Ev r, ‖f (mix s p.1 p.2)‖ ^ 2 ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) := by
    have := mix_rot (r := r) (f := fun p : Ev r × Ev r => ‖f p.1‖ ^ 2) ((hf.cont.comp continuous_fst).norm.pow 2).aestronglyMeasurable h0 h1
    rw [integral_fun_fst (fun z => ‖f z‖ ^ 2), probReal_univ, one_smul] at this
    rw [this, power]
    simp [heat]
  have i1 := (hT.mixL h0 h1).integrable_norm_pow'
  have i2 := (hT.devL h0 h1).integrable_norm_pow'
  have i3 := (hT.averL h0 h1).integrable_norm_pow'
  rw [h2, spread, power, integral_prod _ i1, integral_prod _ i2]
  have e : ∀ x, ∫ y, ‖dev f s (x, y)‖ ^ 2 ∂(stdGaussian (Ev r)) = ∫ y, ‖f (mix s x y)‖ ^ 2 ∂(stdGaussian (Ev r)) - ‖aver f s x‖ ^ 2 := by
    intro x
    have hX := hT.slice s x
    have k1 := hX.integrable_norm_pow'
    have k2 := (ip_int hX (memLp_const (aver f s x))).const_mul 2
    have z1 := integral_sub k1 k2
    have z2 := integral_add (k1.sub k2) (integrable_const (μ := stdGaussian (Ev r)) (‖aver f s x‖ ^ 2))
    simp only [Pi.sub_apply] at z1 z2
    simp only [dev]
    simp_rw [norm_sub_sq_real]
    rw [z2, z1, integral_const_mul]
    simp_rw [real_inner_comm (aver f s x)]
    rw [integral_inner (hX.integrable one_le_two)]
    show _ - 2 * ⟪aver f s x, aver f s x⟫ + _ = _
    rw [real_inner_self_eq_norm_sq]; simp; ring
  simp_rw [e]
  exact integral_sub i1.integral_prod_left i3

/-- The smoothing of a function, on the scale of the full Gaussian vector. -/
def soft (f : Ev r → Ev r) (q : ℝ) (z : Ev r) : Ev r := (Real.sqrt q)⁻¹ • aver f q z

theorem soft_tame (hf : Short f) (q : ℝ) : Tame (soft f q) := by
  have h := (hf.heat q)
  have hc : Continuous (soft f q) := by
    have h2 : Continuous fun z : Ev r => heat f q (Real.sqrt q • z) := h.cont.comp (by fun_prop)
    exact h2.const_smul (Real.sqrt q)⁻¹
  refine ⟨hc, |(Real.sqrt q)⁻¹| * |Real.sqrt q|, |(Real.sqrt q)⁻¹| * ‖heat f q 0‖,
    by positivity, by positivity, fun z => ?_⟩
  rw [soft, norm_smul, Real.norm_eq_abs, aver_heat, mul_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ((h.size _).trans (le_of_eq ?_)) (abs_nonneg _)
  rw [norm_smul, Real.norm_eq_abs]

theorem soft_aver (hf : Short f) {q s : ℝ} (q0 : 0 ≤ q) (q1 : q ≤ 1) (h1 : s ≤ 1) (x : Ev r) :
    aver (soft f q) s x = (Real.sqrt q)⁻¹ • aver f (q * s) x := by
  have hs : 0 ≤ q * (1 - s) := mul_nonneg q0 (by linarith)
  have h2 := hf.heat_step (a := q * s) hs (by nlinarith) (Real.sqrt (q * s) • x)
  rw [show q * s + q * (1 - s) = q by ring] at h2
  rw [aver]
  simp only [soft]
  rw [integral_smul, aver_heat f (q * s), ← h2]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  simp only [aver_heat, mix, smul_add, smul_smul]
  rw [Real.sqrt_mul q0, Real.sqrt_mul q0]

/-- **Smoothing does not increase the normalized residual.** -/
theorem soft_spread (hf : Short f) {q s : ℝ} (q0 : 0 < q) (q1 : q < 1) (h0 : 0 ≤ s) (h1 : s ≤ 1) :
    spread (soft f q) s ≤ (1 - s) * (spread f q / (1 - q)) := by
  have hq := Real.sqrt_pos.mpr q0
  have hT := soft_tame hf q
  have e1 : spread (soft f q) s = q⁻¹ * (power f q - power f (q * s)) := by
    have i1 := (hT.mixL h0 h1).integrable_norm_pow'
    have i2 := (hT.devL h0 h1).integrable_norm_pow'
    have i3 := (hT.averL h0 h1).integrable_norm_pow'
    have h2 : ∫ p : Ev r × Ev r, ‖soft f q (mix s p.1 p.2)‖ ^ 2 ∂((stdGaussian (Ev r)).prod (stdGaussian (Ev r))) = q⁻¹ * power f q := by
      have := mix_rot (r := r) (f := fun p : Ev r × Ev r => ‖soft f q p.1‖ ^ 2) ((hT.1.comp continuous_fst).norm.pow 2).aestronglyMeasurable h0 h1
      rw [this, integral_fun_fst (fun z => ‖soft f q z‖ ^ 2), probReal_univ, one_smul, power, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [soft, norm_smul, mul_pow, aver_heat, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt q0.le]
    have h3 : ∫ x, ‖aver (soft f q) s x‖ ^ 2 ∂(stdGaussian (Ev r)) = q⁻¹ * power f (q * s) := by
      rw [power, ← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      simp only [soft_aver hf q0.le q1.le h1, norm_smul, mul_pow, aver_heat, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt q0.le]
    rw [mul_sub, ← h2, ← h3, spread, integral_prod _ i1, integral_prod _ i2]
    have e : ∀ x, ∫ y, ‖dev (soft f q) s (x, y)‖ ^ 2 ∂(stdGaussian (Ev r)) =
        ∫ y, ‖soft f q (mix s x y)‖ ^ 2 ∂(stdGaussian (Ev r)) - ‖aver (soft f q) s x‖ ^ 2 := by
      intro x
      have hX := hT.slice s x
      have k1 := hX.integrable_norm_pow'
      have k2 := (ip_int hX (memLp_const (aver (soft f q) s x))).const_mul 2
      have z1 := integral_sub k1 k2
      have z2 := integral_add (k1.sub k2) (integrable_const (μ := stdGaussian (Ev r)) (‖aver (soft f q) s x‖ ^ 2))
      simp only [Pi.sub_apply] at z1 z2
      simp only [dev]
      simp_rw [norm_sub_sq_real]
      rw [z2, z1, integral_const_mul]
      simp_rw [real_inner_comm (aver (soft f q) s x)]
      rw [integral_inner (hX.integrable one_le_two)]
      show _ - 2 * ⟪aver (soft f q) s x, aver (soft f q) s x⟫ + _ = _
      rw [real_inner_self_eq_norm_sq]; simp; ring
    simp_rw [e]
    exact integral_sub i1.integral_prod_left i3
  have h4 := chord hf.power_cont (fun a δ ha hδ h => hf.midpoint ha hδ h) (mul_nonneg q0.le h0) (mul_le_of_le_one_right q0.le h1) q1 le_rfl
  rw [e1, spread_eq hf q0.le q1.le]
  have hq1 : 0 < 1 - q := by linarith
  rw [inv_mul_le_iff₀ q0, ← mul_div_assoc, ← mul_div_assoc, le_div_iff₀ hq1]
  calc _ ≤ _ := h4
    _ = _ := by ring

/-- The mean square of the smoothing. -/
theorem soft_norm (hf : Short f) {q : ℝ} (q0 : 0 < q) (q1 : q ≤ 1) :
    ∫ z, ‖soft f q z‖ ^ 2 ∂(stdGaussian (Ev r)) = q⁻¹ * (∫ z, ‖f z‖ ^ 2 ∂(stdGaussian (Ev r)) - spread f q) := by
  have h1 : power f 1 = ∫ z, ‖f z‖ ^ 2 ∂(stdGaussian (Ev r)) := by rw [power]; simp [heat]
  rw [spread_eq hf q0.le q1, ← h1, sub_sub_cancel, power, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  simp only [soft, norm_smul, mul_pow, aver_heat, Real.norm_eq_abs, sq_abs, inv_pow, Real.sq_sqrt q0.le]
end Multi
#print axioms Multi.soft_spread
#print axioms Multi.soft_norm
