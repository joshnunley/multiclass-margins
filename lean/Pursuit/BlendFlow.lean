import Pursuit.BlendPart
import Pursuit.FieldMake
/-! **The change of averages along the exchange.** For almost every disorder the averages are
differentiable in the angle. Integration over the angle and over the disorder can be exchanged. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  {φ : Field Ω T} {G : Measure S}

/-- The derivative of an integral of an exponential with a parameter. -/
theorem exp_deriv {Y : Type} [MeasurableSpace Y] {μ : Measure Y} {E E' : ℝ → Y → ℝ} {V : Y → ℝ} (Em : ∀ θ, Measurable (E θ)) (E'm : ∀ θ, Measurable (E' θ))
    (hE : ∀ θ y, HasDerivAt (fun θ => E θ y) (E' θ y) θ) (hb : ∀ θ y, E θ y + |E' θ y| ≤ V y) (hV : Integrable (fun y => Real.exp (V y)) μ)
    {Ψ : Y → ℝ} (Ψm : Measurable Ψ) {C : ℝ} (hC : ∀ y, |Ψ y| ≤ C) (θ : ℝ) :
    HasDerivAt (fun θ => ∫ y, Ψ y * Real.exp (E θ y) ∂μ) (∫ y, Ψ y * (E' θ y * Real.exp (E θ y)) ∂μ) θ := by
  have b0 (θ y) : Real.exp (E θ y) ≤ Real.exp (V y) := Real.exp_le_exp.mpr (by linarith [hb θ y, abs_nonneg (E' θ y)])
  have b1 (θ y) : |E' θ y| * Real.exp (E θ y) ≤ Real.exp (V y) := by
    have h := Real.add_one_le_exp |E' θ y|
    calc |E' θ y| * Real.exp (E θ y) ≤ Real.exp |E' θ y| * Real.exp (E θ y) := mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = Real.exp (E θ y + |E' θ y|) := by rw [← Real.exp_add, add_comm]
      _ ≤ _ := Real.exp_le_exp.mpr (hb θ y)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun θ y => Ψ y * Real.exp (E θ y)) (F' := fun θ y => Ψ y * (E' θ y * Real.exp (E θ y)))
    (bound := fun y => C * Real.exp (V y)) (s := univ) univ_mem (Eventually.of_forall fun θ => (Ψm.mul (Em θ).exp).aestronglyMeasurable) ?_
    (Ψm.mul ((E'm θ).mul (Em θ).exp)).aestronglyMeasurable (Eventually.of_forall fun y θ _ => ?_) (hV.const_mul C) (Eventually.of_forall fun y θ _ => ?_)).2
  · refine (hV.const_mul C).mono' (Ψm.mul (Em θ).exp).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hC y) (b0 θ y) (Real.exp_pos _).le ((abs_nonneg _).trans (hC y))
  · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (hC y) (b1 θ y) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) ((abs_nonneg _).trans (hC y))
  · have := ((hE θ y).exp).const_mul (Ψ y)
    exact this.congr_deriv (by ring)

namespace Blend
variable {κ : Type} [Fintype κ] (B : Blend φ G κ) {n : ℕ}

theorem X_all : Measurable fun q : ℝ × (Ω × S) => B.X q.1 q.2.1 q.2.2 := by
  refine measurable_pi_lambda _ fun α => ?_
  have h1 : Measurable fun q : ℝ × (Ω × S) => φ.g q.2.1 (B.a α q.2.2) := φ.g_comp ((B.a_meas α).comp measurable_snd.snd) measurable_snd.fst
  have h2 : Measurable fun q : ℝ × (Ω × S) => φ.g q.2.1 (B.b α q.2.2) := φ.g_comp ((B.b_meas α).comp measurable_snd.snd) measurable_snd.fst
  exact ((Real.measurable_sin.comp measurable_fst).mul h1).add ((Real.measurable_cos.comp measurable_fst).mul h2)

theorem at_all {F : Ω → S → (κ → ℝ) → ℝ} (h : Measurable fun q : (Ω × S) × (κ → ℝ) => F q.1.1 q.1.2 q.2) : Measurable fun q : ℝ × (Ω × S) => F q.2.1 q.2.2 (B.X q.1 q.2.1 q.2.2) := by
  have c := h.comp (measurable_snd.prodMk B.X_all)
  exact c

theorem E_all : Measurable fun q : ℝ × (Ω × S) => B.E q.1 q.2.1 q.2.2 := by
  have a := B.H_meas.comp (measurable_snd : Measurable (Prod.snd : ℝ × (Ω × S) → Ω × S))
  have b := B.at_all B.f_meas
  have c : Measurable fun q : ℝ × (Ω × S) => Real.sin q.1 ^ 2 * B.m q.2.2 := ((Real.measurable_sin.comp measurable_fst).pow_const 2).mul (B.m_meas.comp measurable_snd.snd)
  exact (a.add b).add c

theorem slope_all : Measurable fun q : ℝ × (Ω × S) => B.slope q.1 q.2.1 q.2.2 := by
  have s := Real.measurable_sin.comp (measurable_fst : Measurable (Prod.fst : ℝ × (Ω × S) → ℝ))
  have c := Real.measurable_cos.comp (measurable_fst : Measurable (Prod.fst : ℝ × (Ω × S) → ℝ))
  have h (α : κ) : Measurable fun q : ℝ × (Ω × S) => B.f1 α q.2.1 q.2.2 (B.X q.1 q.2.1 q.2.2) * (Real.cos q.1 * φ.g q.2.1 (B.a α q.2.2) - Real.sin q.1 * φ.g q.2.1 (B.b α q.2.2)) := by
    have h1 : Measurable fun q : ℝ × (Ω × S) => φ.g q.2.1 (B.a α q.2.2) := φ.g_comp ((B.a_meas α).comp measurable_snd.snd) measurable_snd.fst
    have h2 : Measurable fun q : ℝ × (Ω × S) => φ.g q.2.1 (B.b α q.2.2) := φ.g_comp ((B.b_meas α).comp measurable_snd.snd) measurable_snd.fst
    exact (B.at_all (B.f1_meas α)).mul ((c.mul h1).sub (s.mul h2))
  exact (Finset.measurable_fun_sum _ fun α _ => h α).add (((s.const_mul 2).mul c).mul (B.m_meas.comp measurable_snd.snd))

/-- The energy is differentiable in the angle. -/
theorem E_deriv (θ : ℝ) (ω : Ω) (σ : S) : HasDerivAt (fun θ => B.E θ ω σ) (B.slope θ ω σ) θ := by
  have hX : HasDerivAt (fun θ => B.X θ ω σ) (fun α => Real.cos θ * φ.g ω (B.a α σ) - Real.sin θ * φ.g ω (B.b α σ)) θ := by
    refine hasDerivAt_pi.mpr fun α => ?_
    have := ((Real.hasDerivAt_sin θ).mul_const (φ.g ω (B.a α σ))).add ((Real.hasDerivAt_cos θ).mul_const (φ.g ω (B.b α σ)))
    exact this.congr_deriv (by ring)
  have h1 : HasDerivAt (fun θ => B.pot θ ω σ) (∑ α, B.f1 α ω σ (B.X θ ω σ) * (Real.cos θ * φ.g ω (B.a α σ) - Real.sin θ * φ.g ω (B.b α σ))) θ :=
    ((B.der1 ω σ (B.X θ ω σ)).comp_hasDerivAt θ hX).congr_deriv (by simp [_root_.sum_apply])
  have h2 : HasDerivAt (fun θ => Real.sin θ ^ 2 * B.m σ) (2 * Real.sin θ * Real.cos θ * B.m σ) θ := by
    have := ((Real.hasDerivAt_sin θ).pow 2).mul_const (B.m σ)
    exact this.congr_deriv (by simp)
  exact ((h1.const_add (B.H ω σ)).add h2).congr_deriv rfl

/-- The envelope of the energy and its slope. -/
def top (ω : Ω) (σ : S) : ℝ := B.H ω σ + |B.f ω σ 0| + 2 * B.L * B.Y ω σ + 3 * B.L

theorem top_le (θ : ℝ) (ω : Ω) (σ : S) : B.E θ ω σ + |B.slope θ ω σ| ≤ B.top ω σ := by
  have a := (abs_le.mp (B.E_le θ ω σ)).2
  have b := B.slope_le θ ω σ
  unfold top
  linarith

/-- The disorder for which every envelope is integrable. -/
def Nice (ω : Ω) : Prop := ∀ K : ℝ, Integrable (fun σ => Real.exp (B.H ω σ + |B.f ω σ 0| + K * ∑ α, (|φ.g ω (B.a α σ)| + |φ.g ω (B.b α σ)|))) G

theorem Nice.top {ω : Ω} (h : B.Nice ω) : Integrable (fun σ => Real.exp (B.top ω σ)) G := by
  refine ((h (2 * B.L)).const_mul (Real.exp (3 * B.L))).congr (Eventually.of_forall fun σ => ?_)
  simp only [← Real.exp_add, Blend.top, Y]
  congr 1; ring

theorem Nice.fine {ω : Ω} (h : B.Nice ω) (θ : ℝ) : (B.at' θ).Fine ω := by
  refine h.top.mono' ((B.at' θ).E_meas ω).exp.aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by linarith [B.top_le θ ω σ, abs_nonneg (B.slope θ ω σ), show (B.at' θ).E ω σ = B.E θ ω σ from rfl])

variable [SigmaFinite G]

/-- The unnormalized average. -/
def num (Ψ : (Fin n → S) → ℝ) (θ : ℝ) (ω : Ω) : ℝ := ∫ s, Ψ s * Real.exp (∑ l, B.E θ ω (s l)) ∂(Measure.pi fun _ : Fin n => G)

/-- Its derivative. -/
def num' (Ψ : (Fin n → S) → ℝ) (θ : ℝ) (ω : Ω) : ℝ := ∫ s, Ψ s * ((∑ l, B.slope θ ω (s l)) * Real.exp (∑ l, B.E θ ω (s l))) ∂(Measure.pi fun _ : Fin n => G)

/-- The normalizer. -/
def tot (θ : ℝ) (ω : Ω) : ℝ := ∫ σ, Real.exp (B.E θ ω σ) ∂G

/-- Its derivative. -/
def tot' (θ : ℝ) (ω : Ω) : ℝ := ∫ σ, B.slope θ ω σ * Real.exp (B.E θ ω σ) ∂G

variable {Ψ : (Fin n → S) → ℝ} {C : ℝ}

theorem Nice.num_deriv {ω : Ω} (h : B.Nice ω) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) (θ : ℝ) : HasDerivAt (fun θ => B.num Ψ θ ω) (B.num' Ψ θ ω) θ := by
  have em (θ) : Measurable fun s : Fin n → S => ∑ l, B.E θ ω (s l) := Finset.measurable_fun_sum _ fun l _ => ((B.at' θ).E_meas ω).comp (measurable_pi_apply l)
  have sm (θ) : Measurable fun s : Fin n → S => ∑ l, B.slope θ ω (s l) := Finset.measurable_fun_sum _ fun l _ => by
    have c := (B.slope_meas θ).comp ((measurable_const (a := ω)).prodMk (measurable_pi_apply (X := fun _ : Fin n => S) l))
    exact c
  refine exp_deriv (V := fun s : Fin n → S => ∑ l, B.top ω (s l)) em sm (fun θ s => HasDerivAt.fun_sum fun l _ => B.E_deriv θ ω (s l)) (fun θ s => ?_) ?_ Ψm hC θ
  · refine (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _)).trans ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun l _ => B.top_le θ ω (s l)
  · simp only [Real.exp_sum]
    exact Integrable.fintype_prod fun _ => h.top

omit [SigmaFinite G] in
theorem Nice.tot_deriv {ω : Ω} (h : B.Nice ω) (θ : ℝ) : HasDerivAt (fun θ => B.tot θ ω) (B.tot' θ ω) θ := by
  have sm (θ) : Measurable (B.slope θ ω) := by
    have c := (B.slope_meas θ).comp ((measurable_const (a := ω)).prodMk measurable_id)
    exact c
  have := exp_deriv (μ := G) (V := B.top ω) (fun θ => (B.at' θ).E_meas ω) sm (fun θ σ => B.E_deriv θ ω σ) (fun θ σ => B.top_le θ ω σ) h.top (Ψ := fun _ => 1) measurable_const (C := 1) (fun _ => by simp) θ
  simp only [one_mul] at this
  exact this

omit [SigmaFinite G] in
theorem Nice.tot_pos [NeZero G] {ω : Ω} (h : B.Nice ω) (θ : ℝ) : 0 < B.tot θ ω := (h.fine B θ).Z_pos

theorem num_meas (Ψm : Measurable Ψ) : Measurable fun q : ℝ × Ω => B.num Ψ q.1 q.2 := by
  have h (l : Fin n) : Measurable fun q : (ℝ × Ω) × (Fin n → S) => B.E q.1.1 q.1.2 (q.2 l) := by
    have c := B.E_all.comp (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk ((measurable_pi_apply l).comp measurable_snd)) : Measurable fun q : (ℝ × Ω) × (Fin n → S) => (q.1.1, (q.1.2, q.2 l)))
    exact c
  exact (((Ψm.comp measurable_snd).mul (Finset.measurable_fun_sum _ fun l _ => h l).exp).stronglyMeasurable.integral_prod_right (ν := Measure.pi fun _ : Fin n => G)).measurable

theorem num'_meas (Ψm : Measurable Ψ) : Measurable fun q : ℝ × Ω => B.num' Ψ q.1 q.2 := by
  have m (l : Fin n) : Measurable fun q : (ℝ × Ω) × (Fin n → S) => (q.1.1, (q.1.2, q.2 l)) := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk ((measurable_pi_apply l).comp measurable_snd))
  have h (l : Fin n) : Measurable fun q : (ℝ × Ω) × (Fin n → S) => B.E q.1.1 q.1.2 (q.2 l) := by
    have c := B.E_all.comp (m l)
    exact c
  have h' (l : Fin n) : Measurable fun q : (ℝ × Ω) × (Fin n → S) => B.slope q.1.1 q.1.2 (q.2 l) := by
    have c := B.slope_all.comp (m l)
    exact c
  exact (((Ψm.comp measurable_snd).mul ((Finset.measurable_fun_sum _ fun l _ => h' l).mul (Finset.measurable_fun_sum _ fun l _ => h l).exp)).stronglyMeasurable.integral_prod_right (ν := Measure.pi fun _ : Fin n => G)).measurable

theorem tot_meas : Measurable fun q : ℝ × Ω => B.tot q.1 q.2 := by
  have m : Measurable fun q : (ℝ × Ω) × S => (q.1.1, (q.1.2, q.2)) := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have c := B.E_all.comp m
  simp only [Function.comp_def] at c
  exact (c.exp.stronglyMeasurable.integral_prod_right (ν := G)).measurable

theorem tot'_meas : Measurable fun q : ℝ × Ω => B.tot' q.1 q.2 := by
  have m : Measurable fun q : (ℝ × Ω) × S => (q.1.1, (q.1.2, q.2)) := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have c := B.E_all.comp m
  have d := B.slope_all.comp m
  simp only [Function.comp_def] at c d
  exact ((d.mul c.exp).stronglyMeasurable.integral_prod_right (ν := G)).measurable

/-- The average over replicas at fixed disorder. -/
def avg (Ψ : (Fin n → S) → ℝ) (θ : ℝ) (ω : Ω) : ℝ := B.num Ψ θ ω / B.tot θ ω ^ n

/-- Its derivative. -/
def rise (Ψ : (Fin n → S) → ℝ) (θ : ℝ) (ω : Ω) : ℝ := B.num' Ψ θ ω / B.tot θ ω ^ n - n * (B.avg Ψ θ ω * (B.tot' θ ω / B.tot θ ω))

theorem avg_meas (Ψm : Measurable Ψ) : Measurable fun q : ℝ × Ω => B.avg Ψ q.1 q.2 := (B.num_meas Ψm).div (B.tot_meas.pow_const n)

theorem rise_meas (Ψm : Measurable Ψ) : Measurable fun q : ℝ × Ω => B.rise Ψ q.1 q.2 :=
  ((B.num'_meas Ψm).div (B.tot_meas.pow_const n)).sub (((B.avg_meas Ψm).mul (B.tot'_meas.div B.tot_meas)).const_mul _)

theorem Nice.avg_deriv [NeZero G] {ω : Ω} (h : B.Nice ω) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) (θ : ℝ) : HasDerivAt (fun θ => B.avg Ψ θ ω) (B.rise Ψ θ ω) θ := by
  have t := h.tot_pos B θ
  have d := (h.num_deriv B Ψm hC θ).div ((h.tot_deriv B θ).pow n) (pow_pos t n).ne'
  refine d.congr_deriv ?_
  rw [rise, avg]
  rcases n with _ | n
  · simp
  · simp only [Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel, Pi.pow_apply]
    field_simp
    ring

/-- The averages are those of the Gibbs measure. -/
theorem Nice.avg_eq [NeZero G] {ω : Ω} (h : B.Nice ω) (Φ : (Fin n → S) → ℝ) (θ : ℝ) :
    ∫ s, Φ s ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω) = (∫ s, Φ s * Real.exp (∑ l, B.E θ ω (s l)) ∂(Measure.pi fun _ : Fin n => G)) / B.tot θ ω ^ n := by
  rw [← Energy.Fine.pi_integral _ (h.fine B θ), ← integral_div]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [Energy.W, Real.exp_sum]
  change (∏ l, Real.exp (B.E θ ω (s l))) / B.tot θ ω ^ n * Φ s = _
  ring

omit [SigmaFinite G] in
theorem one_eq [NeZero G] (Φ : S → ℝ) (θ : ℝ) (ω : Ω) :
    ∫ σ, Φ σ ∂(B.at' θ).gibbs ω = (∫ σ, Φ σ * Real.exp (B.E θ ω σ) ∂G) / B.tot θ ω := by
  rw [(B.at' θ).ave]
  change (∫ σ, Real.exp (B.E θ ω σ) * Φ σ ∂G) / B.tot θ ω = _
  simp only [mul_comm]
end Blend
end Projection.Gibbs
#print axioms Projection.Gibbs.Blend.Nice.avg_deriv
#print axioms Projection.Gibbs.Blend.Nice.avg_eq
