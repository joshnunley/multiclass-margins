import Pursuit.Swap
/-! **Bounded functions of the inputs in the averages.** The state is enlarged by a fair coin. The
potential is changed so that the mean of the coin at a given state is a chosen bounded function of
the inputs. Averages with this function become averages of a function of the enlarged states alone. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]

/-- A fair coin. -/
def coin : Measure Bool := (2⁻¹ : ℝ≥0∞) • Measure.count

instance : IsProbabilityMeasure coin := ⟨by
  rw [coin, Measure.smul_apply, Measure.count_univ, smul_eq_mul]
  simp [ENNReal.inv_mul_cancel]⟩

theorem coin_integral (g : Bool → ℝ) : ∫ b, g b ∂coin = (g true + g false) / 2 := by
  rw [coin, integral_smul_measure, integral_count]
  simp only [Fintype.sum_bool, smul_eq_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

/-- The sign of a coin. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_sq (b : Bool) : sgn b * sgn b = 1 := by cases b <;> simp [sgn]

theorem sgn_abs (b : Bool) : |sgn b| = 1 := by cases b <;> simp [sgn]

variable {φ : Field Ω T} {G : Measure S} {κ : Type} [Fintype κ]

/-- The linear form with given coefficients. -/
def lin (v : κ → ℝ) : (κ → ℝ) →L[ℝ] ℝ := ∑ α, v α • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)

theorem lin_apply (v x : κ → ℝ) : lin v x = ∑ α, v α * x α := by simp [lin, _root_.sum_apply]

/-- A bounded smooth function of the inputs. -/
structure Test (B : Blend φ G κ) where
  q : Ω → S → (κ → ℝ) → ℝ
  q1 : κ → Ω → S → (κ → ℝ) → ℝ
  q2 : κ → κ → Ω → S → (κ → ℝ) → ℝ
  q_meas : Measurable fun z : (Ω × S) × (κ → ℝ) => q z.1.1 z.1.2 z.2
  q1_meas : ∀ α, Measurable fun z : (Ω × S) × (κ → ℝ) => q1 α z.1.1 z.1.2 z.2
  q2_meas : ∀ α β, Measurable fun z : (Ω × S) × (κ → ℝ) => q2 α β z.1.1 z.1.2 z.2
  q_calm : ∀ ε t ω σ, q (φ.move ε t ω) σ = q ω σ
  q1_calm : ∀ α ε t ω σ, q1 α (φ.move ε t ω) σ = q1 α ω σ
  der1 : ∀ ω σ x, HasFDerivAt (q ω σ) (∑ α, q1 α ω σ x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x
  der2 : ∀ α ω σ x, HasFDerivAt (q1 α ω σ) (∑ β, q2 α β ω σ x • (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ)) x
  R : ℝ
  R0 : 0 ≤ R
  q_le : ∀ ω σ x, |q ω σ x| ≤ 1 / 2
  q1_le : ∀ α ω σ x, |q1 α ω σ x| ≤ R
  q2_le : ∀ α β ω σ x, |q2 α β ω σ x| ≤ R

namespace Test
variable {B : Blend φ G κ} (t : Test B)

/-- The weight of a coin. -/
def w (ω : Ω) (z : S × Bool) (x : κ → ℝ) : ℝ := 1 + sgn z.2 * t.q ω z.1 x

theorem w_low (ω : Ω) (z : S × Bool) (x : κ → ℝ) : 1 / 2 ≤ t.w ω z x := by
  have h := t.q_le ω z.1 x
  have : |sgn z.2 * t.q ω z.1 x| ≤ 1 / 2 := by rw [abs_mul, sgn_abs, one_mul]; exact h
  have := (abs_le.mp this).1
  unfold w; linarith

theorem w_high (ω : Ω) (z : S × Bool) (x : κ → ℝ) : t.w ω z x ≤ 3 / 2 := by
  have h := t.q_le ω z.1 x
  have : |sgn z.2 * t.q ω z.1 x| ≤ 1 / 2 := by rw [abs_mul, sgn_abs, one_mul]; exact h
  have := (abs_le.mp this).2
  unfold w; linarith

theorem w_pos (ω : Ω) (z : S × Bool) (x : κ → ℝ) : 0 < t.w ω z x := by linarith [t.w_low ω z x]

theorem w_inv (ω : Ω) (z : S × Bool) (x : κ → ℝ) : |(t.w ω z x)⁻¹| ≤ 2 := by
  rw [abs_of_pos (inv_pos.mpr (t.w_pos ω z x))]
  exact (inv_anti₀ (by norm_num) (t.w_low ω z x)).trans (by norm_num)

theorem log_le (ω : Ω) (z : S × Bool) (x : κ → ℝ) : |Real.log (t.w ω z x)| ≤ 1 := by
  have p := t.w_pos ω z x
  refine abs_le.mpr ⟨?_, ?_⟩
  · have a := Real.one_sub_inv_le_log_of_pos p
    have b := (abs_le.mp (t.w_inv ω z x)).2
    linarith
  · have a := Real.log_le_sub_one_of_pos p
    linarith [t.w_high ω z x]

theorem fst_meas : Measurable fun z : (Ω × (S × Bool)) × (κ → ℝ) => ((z.1.1, z.1.2.1), z.2) := (measurable_fst.fst.prodMk measurable_fst.snd.fst).prodMk measurable_snd

theorem sgn_meas : Measurable fun z : (Ω × (S × Bool)) × (κ → ℝ) => sgn z.1.2.2 := (measurable_of_countable sgn).comp measurable_fst.snd.snd

theorem w_meas : Measurable fun z : (Ω × (S × Bool)) × (κ → ℝ) => t.w z.1.1 z.1.2 z.2 := by
  have a := t.q_meas.comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  simp only [Function.comp_def] at a
  exact (sgn_meas.mul a).const_add 1

theorem w_deriv (ω : Ω) (z : S × Bool) (x : κ → ℝ) : HasFDerivAt (t.w ω z) (sgn z.2 • lin fun α => t.q1 α ω z.1 x) x :=
  ((t.der1 ω z.1 x).const_mul (sgn z.2)).const_add 1

/-- The first derivatives of the changed potential. -/
def p1 (α : κ) (ω : Ω) (z : S × Bool) (x : κ → ℝ) : ℝ := B.f1 α ω z.1 x + sgn z.2 * t.q1 α ω z.1 x * (t.w ω z x)⁻¹

/-- The second derivatives of the changed potential. -/
def p2 (α β : κ) (ω : Ω) (z : S × Bool) (x : κ → ℝ) : ℝ :=
  B.f2 α β ω z.1 x + (sgn z.2 * t.q2 α β ω z.1 x * (t.w ω z x)⁻¹ - t.q1 α ω z.1 x * t.q1 β ω z.1 x * ((t.w ω z x)⁻¹ * (t.w ω z x)⁻¹))

theorem p1_deriv (ω : Ω) (z : S × Bool) (x : κ → ℝ) :
    HasFDerivAt (fun x => B.f ω z.1 x + Real.log (t.w ω z x)) (∑ α, t.p1 α ω z x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x := by
  refine ((B.der1 ω z.1 x).add ((t.w_deriv ω z x).log (t.w_pos ω z x).ne')).congr_fderiv ?_
  change lin (fun α => B.f1 α ω z.1 x) + (t.w ω z x)⁻¹ • (sgn z.2 • lin fun α => t.q1 α ω z.1 x) = lin fun α => t.p1 α ω z x
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, _root_.smul_apply, lin_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, p1]
  exact Finset.sum_congr rfl fun α _ => by ring

theorem p2_deriv (α : κ) (ω : Ω) (z : S × Bool) (x : κ → ℝ) :
    HasFDerivAt (t.p1 α ω z) (∑ β, t.p2 α β ω z x • (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ)) x := by
  have i := (hasDerivAt_inv (t.w_pos ω z x).ne').comp_hasFDerivAt x (t.w_deriv ω z x)
  have a := ((t.der2 α ω z.1 x).const_mul (sgn z.2)).mul i
  refine ((B.der2 α ω z.1 x).add a).congr_fderiv ?_
  change lin (fun β => B.f2 α β ω z.1 x) + ((sgn z.2 * t.q1 α ω z.1 x) • (-(t.w ω z x ^ 2)⁻¹ • (sgn z.2 • lin fun β => t.q1 β ω z.1 x)) + (t.w ω z x)⁻¹ • (sgn z.2 • lin fun β => t.q2 α β ω z.1 x)) =
    lin fun β => t.p2 α β ω z x
  refine ContinuousLinearMap.ext fun v => ?_
  simp only [_root_.add_apply, _root_.smul_apply, lin_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib, p2]
  refine Finset.sum_congr rfl fun β _ => ?_
  have s := sgn_sq z.2
  rw [sq, mul_inv]
  linear_combination (-(t.q1 α ω z.1 x * t.q1 β ω z.1 x * ((t.w ω z x)⁻¹ * (t.w ω z x)⁻¹) * v β)) * s

theorem p1_meas (α : κ) : Measurable fun z : (Ω × (S × Bool)) × (κ → ℝ) => t.p1 α z.1.1 z.1.2 z.2 := by
  have a := (B.f1_meas α).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  have b := (t.q1_meas α).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  simp only [Function.comp_def] at a b
  exact a.add ((sgn_meas.mul b).mul t.w_meas.inv)

theorem p2_meas (α β : κ) : Measurable fun z : (Ω × (S × Bool)) × (κ → ℝ) => t.p2 α β z.1.1 z.1.2 z.2 := by
  have a := (B.f2_meas α β).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  have b := (t.q1_meas α).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  have b' := (t.q1_meas β).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  have c := (t.q2_meas α β).comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
  simp only [Function.comp_def] at a b b' c
  exact a.add (((sgn_meas.mul c).mul t.w_meas.inv).sub ((b.mul b').mul (t.w_meas.inv.mul t.w_meas.inv)))

/-- The bound for the derivatives. -/
def cap : ℝ := B.L + (2 * t.R + 4 * t.R ^ 2)

theorem cap_ge : B.L ≤ t.cap := by
  have := t.R0
  unfold cap; nlinarith [sq_nonneg t.R]

theorem p1_le (α : κ) (ω : Ω) (z : S × Bool) (x : κ → ℝ) : |t.p1 α ω z x| ≤ t.cap := by
  refine (abs_add_le _ _).trans (add_le_add (B.f1_le _ _ _ _) ?_)
  rw [abs_mul, abs_mul, sgn_abs, one_mul]
  have := mul_le_mul (t.q1_le α ω z.1 x) (t.w_inv ω z x) (abs_nonneg _) t.R0
  nlinarith [sq_nonneg t.R]

theorem p2_le (α β : κ) (ω : Ω) (z : S × Bool) (x : κ → ℝ) : |t.p2 α β ω z x| ≤ t.cap := by
  refine (abs_add_le _ _).trans (add_le_add (B.f2_le _ _ _ _ _) ((abs_sub _ _).trans ?_))
  have i := t.w_inv ω z x
  have a := mul_le_mul (t.q2_le α β ω z.1 x) i (abs_nonneg _) t.R0
  have b := mul_le_mul (mul_le_mul (t.q1_le α ω z.1 x) (t.q1_le β ω z.1 x) (abs_nonneg _) t.R0) (mul_le_mul i i (abs_nonneg _) (by norm_num))
    (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (mul_nonneg t.R0 t.R0)
  rw [abs_mul, abs_mul, sgn_abs, one_mul, abs_mul, abs_mul, abs_mul]
  nlinarith

/-- **The system with the coin.** -/
def mark : Blend φ (G.prod coin) κ where
  H ω z := B.H ω z.1
  H_meas := B.H_meas.comp (measurable_fst.prodMk measurable_snd.fst)
  H_calm ε u ω z := B.H_calm ε u ω z.1
  a α z := B.a α z.1
  b α z := B.b α z.1
  a_meas α := (B.a_meas α).comp measurable_fst
  b_meas α := (B.b_meas α).comp measurable_fst
  cov := B.cov
  cov_meas := B.cov_meas
  v := B.v
  cov_le := B.cov_le
  size_le := B.size_le
  add := B.add
  ab α β z z' := B.ab α β z.1 z'.1
  ba α β z z' := B.ba α β z.1 z'.1
  f ω z x := B.f ω z.1 x + Real.log (t.w ω z x)
  f1 := t.p1
  f2 := t.p2
  f_meas := by
    have a := B.f_meas.comp (fst_meas (Ω := Ω) (S := S) (κ := κ))
    simp only [Function.comp_def] at a
    exact a.add t.w_meas.log
  f1_meas := t.p1_meas
  f2_meas := t.p2_meas
  f_calm ε u ω z := by funext x; simp only [w, B.f_calm, t.q_calm]
  f1_calm α ε u ω z := by funext x; simp only [p1, w, B.f1_calm, t.q_calm, t.q1_calm]
  der1 := t.p1_deriv
  der2 := t.p2_deriv
  L := t.cap
  L0 := B.L0.trans t.cap_ge
  f1_le := t.p1_le
  f2_le := t.p2_le
  m z := B.m z.1
  m_meas := B.m_meas.comp measurable_fst
  m_le z := (B.m_le z.1).trans t.cap_ge
  env := B.env.mono fun ω h K => by
    have i := ((h K).comp_fst coin).const_mul (Real.exp 1)
    have m1 : Measurable fun z : S × Bool => B.H ω z.1 := (B.H_meas.comp measurable_prodMk_left).comp measurable_fst
    have m2 : Measurable fun z : S × Bool => B.f ω z.1 0 := B.f_meas.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_const)
    have m3 : Measurable fun z : S × Bool => t.w ω z 0 := t.w_meas.comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)
    have m4 (c : κ → S → T) (hc : ∀ α, Measurable (c α)) (α : κ) : Measurable fun z : S × Bool => φ.g ω (c α z.1) := φ.meas.comp (measurable_const.prodMk ((hc α).comp measurable_fst))
    refine i.mono' (((m1.add (m2.add m3.log).abs).add ((Finset.measurable_fun_sum _ fun α _ => (m4 B.a B.a_meas α).abs.add (m4 B.b B.b_meas α).abs).const_mul K)).exp).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := (abs_add_le (B.f ω z.1 0) (Real.log (t.w ω z 0))).trans (add_le_add le_rfl (t.log_le ω z 0))
    linarith

theorem mark_even (h : B.Even) : t.mark.Even := ⟨fun z => h.jump z.1, fun z => h.m z.1⟩

variable [SigmaFinite G] [NeZero G]

instance : NeZero (G.prod coin) := ⟨fun h => by
  have := Measure.fst_prod (μ := G) (ν := coin)
  rw [h, Measure.fst_zero] at this
  exact NeZero.ne G this.symm⟩

/-- The function at the inputs of a state. -/
def at' (θ : ℝ) (ω : Ω) (σ : S) : ℝ := t.q ω σ (B.X θ ω σ)

theorem at_meas (θ : ℝ) : Measurable fun z : Ω × S => t.at' θ z.1 z.2 := B.at_meas θ t.q_meas

theorem mark_E (θ : ℝ) (ω : Ω) (z : S × Bool) : Real.exp ((t.mark.at' θ).E ω z) = Real.exp ((B.at' θ).E ω z.1) * (1 + sgn z.2 * t.at' θ ω z.1) := by
  have e : (t.mark.at' θ).E ω z = (B.at' θ).E ω z.1 + Real.log (t.w ω z (B.X θ ω z.1)) := by
    change B.H ω z.1 + (B.f ω z.1 (B.X θ ω z.1) + Real.log (t.w ω z (B.X θ ω z.1))) + Real.sin θ ^ 2 * B.m z.1 = B.H ω z.1 + B.f ω z.1 (B.X θ ω z.1) + Real.sin θ ^ 2 * B.m z.1 + _
    ring
  rw [e, Real.exp_add, Real.exp_log (t.w_pos _ _ _)]; rfl

/-- The coins at fixed states. -/
theorem coins {n : ℕ} (c : Fin n → ℝ) (o : Option (Fin n)) : ∫ b : Fin n → Bool, (∏ i, (1 + sgn (b i) * c i)) * o.elim 1 (fun l => sgn (b l)) ∂(Measure.pi fun _ => coin) = o.elim 1 c := by
  classical
  have e (b : Fin n → Bool) : (∏ i, (1 + sgn (b i) * c i)) * o.elim 1 (fun l => sgn (b l)) = ∏ i, ((1 + sgn (b i) * c i) * if o = some i then sgn (b i) else 1) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    rcases o with _ | l
    · simp
    · simp only [Option.elim_some, Option.some.injEq, Finset.prod_ite_eq, Finset.mem_univ, if_true]
  simp_rw [e]
  rw [integral_fintype_prod_eq_prod (fun i b => (1 + sgn b * c i) * if o = some i then sgn b else 1)]
  have f (i : Fin n) : ∫ b, (1 + sgn b * c i) * (if o = some i then sgn b else 1) ∂coin = if o = some i then c i else 1 := by
    rw [coin_integral]
    split_ifs <;> simp only [sgn, if_true, Bool.false_eq_true, if_false] <;> ring
  simp_rw [f]
  rcases o with _ | l
  · simp
  · simp only [Option.elim_some, Option.some.injEq, Finset.prod_ite_eq, Finset.mem_univ, if_true]

/-- **The coin replaces the function.** -/
theorem mark_av (θ : ℝ) {n : ℕ} (o : Option (Fin n)) {Φ : Ω → (Fin n → S) → ℝ} (m : Measurable (Function.uncurry Φ)) {C : ℝ} (hC : ∀ ω s, |Φ ω s| ≤ C) :
    (t.mark.at' θ).av n (fun ω s => Φ ω (fun i => (s i).1) * o.elim 1 fun l => sgn (s l).2) = (B.at' θ).av n fun ω s => Φ ω s * o.elim 1 fun l => t.at' θ ω (s l) := by
  refine integral_congr_ae ?_
  filter_upwards [B.fine θ, t.mark.fine θ] with ω h h'
  have hz : (t.mark.at' θ).Z ω = (B.at' θ).Z ω := by
    have i : Integrable (fun z => Real.exp ((t.mark.at' θ).E ω z)) (G.prod coin) := h'
    rw [Energy.Z, integral_prod _ i, Energy.Z]
    refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
    simp only [t.mark_E, coin_integral, sgn, if_true, Bool.false_eq_true, if_false]
    ring
  have F' : (t.mark.at' θ).Fine ω := h'
  have F : (B.at' θ).Fine ω := h
  have p' := Energy.Fine.pi_integral _ F' (n := n) fun s => Φ ω (fun i => (s i).1) * o.elim 1 fun l => sgn (s l).2
  have p := Energy.Fine.pi_integral _ F (n := n) fun s => Φ ω s * o.elim 1 fun l => t.at' θ ω (s l)
  refine p'.symm.trans (Eq.trans ?_ p)
  let e := MeasurableEquiv.arrowProdEquivProdArrow S Bool (Fin n)
  have he : MeasurePreserving e (Measure.pi fun _ : Fin n => G.prod coin) ((Measure.pi fun _ : Fin n => G).prod (Measure.pi fun _ : Fin n => coin)) :=
    measurePreserving_arrowProdEquivProdArrow S Bool (Fin n) (fun _ => G) fun _ => coin
  let K : (Fin n → S) × (Fin n → Bool) → ℝ := fun z =>
    ((B.at' θ).W n (ω, z.1) * Φ ω z.1) * ((∏ i, (1 + sgn (z.2 i) * t.at' θ ω (z.1 i))) * o.elim 1 fun l => sgn (z.2 l))
  have w (s : Fin n → S × Bool) : (t.mark.at' θ).W n (ω, s) * (Φ ω (fun i => (s i).1) * o.elim 1 fun l => sgn (s l).2) = K (e s) := by
    change _ = ((B.at' θ).W n (ω, fun i => (s i).1) * Φ ω fun i => (s i).1) * ((∏ i, (1 + sgn (s i).2 * t.at' θ ω (s i).1)) * o.elim 1 fun l => sgn (s l).2)
    simp only [Energy.W, hz, t.mark_E, Finset.prod_mul_distrib]
    ring
  have ma : Measurable (t.at' θ ω) := (t.at_meas θ).comp measurable_prodMk_left
  have mo : Measurable fun b : Fin n → Bool => o.elim (1:ℝ) fun l => sgn (b l) := measurable_of_countable _
  have mK : Measurable K := by
    have a1 : Measurable fun s : Fin n → S => (B.at' θ).W n (ω, s) := (B.at' θ).W_meas.comp measurable_prodMk_left
    have a2 : Measurable fun s : Fin n → S => Φ ω s := m.comp measurable_prodMk_left
    refine ((a1.mul a2).comp measurable_fst).mul ((Finset.measurable_fun_prod _ fun i _ => ?_).mul (mo.comp measurable_snd))
    exact (((measurable_of_countable sgn).comp ((measurable_pi_apply i).comp measurable_snd)).mul (ma.comp ((measurable_pi_apply i).comp measurable_fst))).const_add 1
  have bo (b : Fin n → Bool) : |o.elim (1:ℝ) fun l => sgn (b l)| ≤ 1 := by
    rcases o with _ | l
    · simp
    · simp [sgn_abs]
  have iK : Integrable K ((Measure.pi fun _ : Fin n => G).prod (Measure.pi fun _ : Fin n => coin)) := by
    rw [← he.integrable_comp_emb e.measurableEmbedding]
    have q : K ∘ e = fun s => (t.mark.at' θ).W n (ω, s) * (Φ ω (fun i => (s i).1) * o.elim 1 fun l => sgn (s l).2) := funext fun s => (w s).symm
    rw [q]
    have iw : Integrable (fun s => (t.mark.at' θ).W n (ω, s)) (Measure.pi fun _ : Fin n => G.prod coin) := by
      simp only [Energy.W]
      exact (Integrable.fintype_prod fun _ => F').div_const _
    refine (iw.mul_const C).mono' ?_ (Eventually.of_forall fun s => ?_)
    · rw [← q]; exact (mK.comp e.measurable).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ((t.mark.at' θ).W_nonneg _), abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ ((t.mark.at' θ).W_nonneg _)
      exact (mul_le_mul (hC ω _) (bo fun i => (s i).2) (abs_nonneg _) ((abs_nonneg _).trans (hC ω fun i => (s i).1))).trans (mul_one C).le
  have r := he.integral_comp e.measurableEmbedding K
  rw [integral_prod _ iK] at r
  simp_rw [w]
  refine r.trans (integral_congr_ae (Eventually.of_forall fun s => ?_))
  simp only [K]
  rw [integral_const_mul, coins, mul_assoc]

/-- Averages that do not use the coins. -/
theorem mark_free (θ : ℝ) {n : ℕ} {Φ : Ω → (Fin n → S) → ℝ} (m : Measurable (Function.uncurry Φ)) {C : ℝ} (hC : ∀ ω s, |Φ ω s| ≤ C) :
    (t.mark.at' θ).av n (fun ω s => Φ ω fun i => (s i).1) = (B.at' θ).av n Φ := by
  have := t.mark_av θ (n := n) none m hC
  simpa using this

/-- The mean difference of the covariances does not change. -/
theorem mark_off (θ : ℝ) : t.mark.off θ = B.off θ := t.mark_free θ B.off_meas fun _ _ => B.gap_le _ _
end Test
end Projection.Gibbs
#print axioms Projection.Gibbs.Test.mark
#print axioms Projection.Gibbs.Test.mark_av
#print axioms Projection.Gibbs.Test.mark_off
