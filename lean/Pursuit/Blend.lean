import Pursuit.Probe
/-! **Exchange of two Gaussian inputs.** The energy is a smooth function of finitely many inputs. Each
input is a rotation of two independent Gaussian fields. The mean of the slope in the angle is a sum
over pairs of replicas of the difference of the two covariances. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]

/-- Two inputs for one smooth potential. The function `m` is a correction that grows with the angle. -/
structure Blend (φ : Field Ω T) (G : Measure S) (κ : Type) [Fintype κ] where
  H : Ω → S → ℝ
  H_meas : Measurable (Function.uncurry H)
  H_calm : ∀ ε t ω σ, H (φ.move ε t ω) σ = H ω σ
  a : κ → S → T
  b : κ → S → T
  a_meas : ∀ α, Measurable (a α)
  b_meas : ∀ α, Measurable (b α)
  cov : T → T → ℝ
  cov_meas : Measurable (Function.uncurry cov)
  v : ℝ
  cov_le : ∀ t u, |cov t u| ≤ v
  size_le : ∀ t, φ.size t ≤ v
  add : ∀ ε t ω u, φ.g (φ.move ε t ω) u = φ.g ω u + ε * cov t u
  ab : ∀ α β σ σ', cov (a α σ) (b β σ') = 0
  ba : ∀ α β σ σ', cov (b α σ) (a β σ') = 0
  f : Ω → S → (κ → ℝ) → ℝ
  f1 : κ → Ω → S → (κ → ℝ) → ℝ
  f2 : κ → κ → Ω → S → (κ → ℝ) → ℝ
  f_meas : Measurable fun q : (Ω × S) × (κ → ℝ) => f q.1.1 q.1.2 q.2
  f1_meas : ∀ α, Measurable fun q : (Ω × S) × (κ → ℝ) => f1 α q.1.1 q.1.2 q.2
  f2_meas : ∀ α β, Measurable fun q : (Ω × S) × (κ → ℝ) => f2 α β q.1.1 q.1.2 q.2
  f_calm : ∀ ε t ω σ, f (φ.move ε t ω) σ = f ω σ
  f1_calm : ∀ α ε t ω σ, f1 α (φ.move ε t ω) σ = f1 α ω σ
  der1 : ∀ ω σ x, HasFDerivAt (f ω σ) (∑ α, f1 α ω σ x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x
  der2 : ∀ α ω σ x, HasFDerivAt (f1 α ω σ) (∑ β, f2 α β ω σ x • (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ)) x
  L : ℝ
  L0 : 0 ≤ L
  f1_le : ∀ α ω σ x, |f1 α ω σ x| ≤ L
  f2_le : ∀ α β ω σ x, |f2 α β ω σ x| ≤ L
  m : S → ℝ
  m_meas : Measurable m
  m_le : ∀ σ, |m σ| ≤ L
  env : ∀ᵐ ω ∂φ.P, ∀ K : ℝ, Integrable (fun σ => Real.exp (H ω σ + |f ω σ 0| + K * ∑ α, (|φ.g ω (a α σ)| + |φ.g ω (b α σ)|))) G

variable {φ : Field Ω T} {G : Measure S} {κ : Type} [Fintype κ]

/-- A function of several variables with bounded partial derivatives. -/
theorem partial_lip {F : (κ → ℝ) → ℝ} {F1 : κ → (κ → ℝ) → ℝ} (h : ∀ x, HasFDerivAt F (∑ α, F1 α x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x)
    {L : ℝ} (hL : ∀ α x, |F1 α x| ≤ L) (x y : κ → ℝ) : |F x - F y| ≤ L * ∑ α, |x α - y α| := by
  have l (s : ℝ) : HasDerivAt (fun s : ℝ => y + s • (x - y)) (x - y) s := by
    simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
  have d (s : ℝ) : HasDerivAt (fun s : ℝ => F (y + s • (x - y))) (∑ α, F1 α (y + s • (x - y)) * (x α - y α)) s := by
    exact ((h (y + s • (x - y))).comp_hasDerivAt s (l s)).congr_deriv (by simp [_root_.sum_apply])
  have b := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s : ℝ => F (y + s • (x - y))) (s := Icc (0:ℝ) 1) (C := L * ∑ α, |x α - y α|)
    (fun s _ => (d s).hasDerivWithinAt) (fun s _ => by
      rw [Real.norm_eq_abs, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hL _ _) (abs_nonneg _)) (convex_Icc 0 1) (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  simpa using b

namespace Blend
variable (B : Blend φ G κ)

/-- The inputs at an angle. -/
def X (θ : ℝ) (ω : Ω) (σ : S) : κ → ℝ := fun α => Real.sin θ * φ.g ω (B.a α σ) + Real.cos θ * φ.g ω (B.b α σ)

/-- The change of the inputs along a shift. -/
def dir (θ : ℝ) (t : T) (σ : S) : κ → ℝ := fun α => Real.sin θ * B.cov t (B.a α σ) + Real.cos θ * B.cov t (B.b α σ)

theorem X_meas (θ : ℝ) : Measurable fun q : Ω × S => B.X θ q.1 q.2 :=
  measurable_pi_lambda _ fun α => ((φ.meas.comp (measurable_fst.prodMk ((B.a_meas α).comp measurable_snd))).const_mul _).add
    ((φ.meas.comp (measurable_fst.prodMk ((B.b_meas α).comp measurable_snd))).const_mul _)

theorem dir_meas (θ : ℝ) : Measurable fun q : T × S => B.dir θ q.1 q.2 :=
  measurable_pi_lambda _ fun α => ((B.cov_meas.comp (measurable_fst.prodMk ((B.a_meas α).comp measurable_snd))).const_mul _).add
    ((B.cov_meas.comp (measurable_fst.prodMk ((B.b_meas α).comp measurable_snd))).const_mul _)

theorem X_move (θ ε : ℝ) (t : T) (ω : Ω) (σ : S) : B.X θ (φ.move ε t ω) σ = B.X θ ω σ + ε • B.dir θ t σ := by
  funext α
  simp only [X, dir, B.add, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem v_nonneg [Nonempty T] : 0 ≤ B.v := (abs_nonneg _).trans (B.cov_le (Classical.arbitrary T) (Classical.arbitrary T))

theorem dir_le (θ : ℝ) (t : T) (σ : S) (α : κ) : |B.dir θ t σ α| ≤ 2 * B.v := by
  have hv : 0 ≤ B.v := (abs_nonneg _).trans (B.cov_le t t)
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, two_mul]
  exact add_le_add ((mul_le_mul (Real.abs_sin_le_one θ) (B.cov_le _ _) (abs_nonneg _) zero_le_one).trans (one_mul _).le)
    ((mul_le_mul (Real.abs_cos_le_one θ) (B.cov_le _ _) (abs_nonneg _) zero_le_one).trans (one_mul _).le)

/-- The absolute size of the inputs. -/
def Y (ω : Ω) (σ : S) : ℝ := ∑ α, (|φ.g ω (B.a α σ)| + |φ.g ω (B.b α σ)|)

theorem Y_nonneg (ω : Ω) (σ : S) : 0 ≤ B.Y ω σ := Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)

theorem Y_meas : Measurable fun q : Ω × S => B.Y q.1 q.2 :=
  Finset.measurable_fun_sum _ fun α _ => (φ.meas.comp (measurable_fst.prodMk ((B.a_meas α).comp measurable_snd))).abs.add
    (φ.meas.comp (measurable_fst.prodMk ((B.b_meas α).comp measurable_snd))).abs

theorem X_le (θ : ℝ) (ω : Ω) (σ : S) : ∑ α, |B.X θ ω σ α| ≤ B.Y ω σ := by
  refine Finset.sum_le_sum fun α _ => (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ)) (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ))

/-- The potential at an angle. -/
def pot (θ : ℝ) (ω : Ω) (σ : S) : ℝ := B.f ω σ (B.X θ ω σ)

theorem pot_le (θ : ℝ) (ω : Ω) (σ : S) : |B.pot θ ω σ| ≤ |B.f ω σ 0| + B.L * B.Y ω σ := by
  have h := partial_lip (B.der1 ω σ) (fun α x => B.f1_le α ω σ x) (B.X θ ω σ) 0
  simp only [Pi.zero_apply, sub_zero] at h
  have h' := mul_le_mul_of_nonneg_left (B.X_le θ ω σ) B.L0
  have t := abs_sub_abs_le_abs_sub (B.f ω σ (B.X θ ω σ)) (B.f ω σ 0)
  unfold pot
  linarith

theorem at_meas (θ : ℝ) {F : Ω → S → (κ → ℝ) → ℝ} (h : Measurable fun q : (Ω × S) × (κ → ℝ) => F q.1.1 q.1.2 q.2) : Measurable fun q : Ω × S => F q.1 q.2 (B.X θ q.1 q.2) :=
  h.comp (measurable_id.prodMk (B.X_meas θ))

/-- The energy at an angle. -/
def E (θ : ℝ) (ω : Ω) (σ : S) : ℝ := B.H ω σ + B.pot θ ω σ + Real.sin θ ^ 2 * B.m σ

theorem E_meas (θ : ℝ) : Measurable (Function.uncurry (B.E θ)) :=
  (B.H_meas.add (B.at_meas θ B.f_meas)).add ((B.m_meas.comp measurable_snd).const_mul _)

theorem E_le (θ : ℝ) (ω : Ω) (σ : S) : |B.E θ ω σ - B.H ω σ| ≤ |B.f ω σ 0| + B.L * B.Y ω σ + B.L := by
  have h := B.pot_le θ ω σ
  have h' : |Real.sin θ ^ 2 * B.m σ| ≤ B.L := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.sin_sq_le_one θ)).trans (B.m_le σ)
  have e : B.E θ ω σ - B.H ω σ = B.pot θ ω σ + Real.sin θ ^ 2 * B.m σ := by rw [E]; ring
  rw [e]
  exact (abs_add_le _ _).trans (add_le_add h h')

theorem line_deriv (θ : ℝ) (ω : Ω) (t : T) (σ : S) {F : (κ → ℝ) → ℝ} {F1 : κ → (κ → ℝ) → ℝ}
    (h : ∀ x, HasFDerivAt F (∑ α, F1 α x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x) :
    HasDerivAt (fun ε : ℝ => F (B.X θ ω σ + ε • B.dir θ t σ)) (∑ α, F1 α (B.X θ ω σ) * B.dir θ t σ α) 0 := by
  have l : HasDerivAt (fun s : ℝ => B.X θ ω σ + s • B.dir θ t σ) (B.dir θ t σ) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (B.dir θ t σ)).const_add (B.X θ ω σ)
  exact ((h (B.X θ ω σ + (0:ℝ) • B.dir θ t σ)).comp_hasDerivAt 0 l).congr_deriv (by simp [_root_.sum_apply])

theorem line_lip (θ : ℝ) (ω : Ω) (t : T) (σ : S) {F : (κ → ℝ) → ℝ} {F1 : κ → (κ → ℝ) → ℝ}
    (h : ∀ x, HasFDerivAt F (∑ α, F1 α x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x) (hL : ∀ α x, |F1 α x| ≤ B.L) (ε ε' : ℝ) :
    |F (B.X θ ω σ + ε • B.dir θ t σ) - F (B.X θ ω σ + ε' • B.dir θ t σ)| ≤ B.L * (Fintype.card κ * (2 * B.v)) * |ε - ε'| := by
  refine (partial_lip h hL _ _).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ B.L0
  have q (α : κ) : |(B.X θ ω σ + ε • B.dir θ t σ) α - (B.X θ ω σ + ε' • B.dir θ t σ) α| ≤ 2 * B.v * |ε - ε'| := by
    have : (B.X θ ω σ + ε • B.dir θ t σ) α - (B.X θ ω σ + ε' • B.dir θ t σ) α = B.dir θ t σ α * (ε - ε') := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_right (B.dir_le θ t σ α) (abs_nonneg _)
  refine (Finset.sum_le_sum fun α _ => q α).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

theorem fine (θ : ℝ) : ∀ᵐ ω ∂φ.P, Integrable (fun σ => Real.exp (B.E θ ω σ)) G := B.env.mono fun ω h => by
  refine ((h B.L).const_mul (Real.exp B.L)).mono' ((B.E_meas θ).comp measurable_prodMk_left).exp.aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have := (abs_le.mp (B.E_le θ ω σ)).2
  change _ ≤ B.L + (B.H ω σ + |B.f ω σ 0| + B.L * B.Y ω σ)
  linarith

/-- The energy at an angle, with its change along a shift. -/
def at' (θ : ℝ) : Energy φ G where
  E := B.E θ
  meas := B.E_meas θ
  D ε ω t σ := B.f ω σ (B.X θ ω σ + ε • B.dir θ t σ) - B.f ω σ (B.X θ ω σ)
  D_meas ε := by
    have h1 : Measurable fun q : (Ω × T) × S => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
    have h2 : Measurable fun q : (Ω × T) × S => B.X θ q.1.1 q.2 := (B.X_meas θ).comp h1
    have h3 : Measurable fun q : (Ω × T) × S => B.dir θ q.1.2 q.2 := (B.dir_meas θ).comp (measurable_fst.snd.prodMk measurable_snd)
    exact (B.f_meas.comp (h1.prodMk (h2.add (h3.const_smul ε)))).sub (B.f_meas.comp (h1.prodMk h2))
  D' ω t σ := ∑ α, B.f1 α ω σ (B.X θ ω σ) * B.dir θ t σ α
  D'_meas := by
    have h1 : Measurable fun q : (Ω × T) × S => (q.1.1, q.2) := measurable_fst.fst.prodMk measurable_snd
    have h2 : Measurable fun q : (Ω × T) × S => B.X θ q.1.1 q.2 := (B.X_meas θ).comp h1
    have h3 : Measurable fun q : (Ω × T) × S => B.dir θ q.1.2 q.2 := (B.dir_meas θ).comp (measurable_fst.snd.prodMk measurable_snd)
    exact Finset.measurable_fun_sum _ fun α _ => ((B.f1_meas α).comp (h1.prodMk h2)).mul ((measurable_pi_apply α).comp h3)
  rate := B.L * (Fintype.card κ * (2 * B.v))
  step ε t ω σ := by
    simp only [E, pot, B.H_calm, B.f_calm, B.X_move]; ring
  lip ω t σ ε ε' _ _ := by
    rw [sub_sub_sub_cancel_right]
    exact B.line_lip θ ω t σ (B.der1 ω σ) (fun α x => B.f1_le α ω σ x) ε ε'
  der ω t σ := (B.line_deriv θ ω t σ (B.der1 ω σ)).sub_const _
  fin := B.fine θ

/-- The difference of the two covariances. -/
def jump (σ σ' : S) (α β : κ) : ℝ := B.cov (B.a α σ) (B.a β σ') - B.cov (B.b α σ) (B.b β σ')

/-- The term of a pair of states. -/
def pair (θ : ℝ) (ω : Ω) (σ σ' : S) : ℝ := ∑ α, ∑ β, B.f1 α ω σ (B.X θ ω σ) * B.jump σ σ' α β * B.f1 β ω σ' (B.X θ ω σ')

/-- The term of one state. -/
def self (θ : ℝ) (ω : Ω) (σ : S) : ℝ := ∑ α, ∑ β, B.jump σ σ α β * B.f2 α β ω σ (B.X θ ω σ) + 2 * B.m σ

/-- The mean of the term of a pair over the second state. -/
def next (θ : ℝ) (ω : Ω) (σ : S) : ℝ := ∫ σ', B.pair θ ω σ σ' ∂(B.at' θ).gibbs ω

/-- The derivative of the energy in the angle. -/
def slope (θ : ℝ) (ω : Ω) (σ : S) : ℝ :=
  ∑ α, B.f1 α ω σ (B.X θ ω σ) * (Real.cos θ * φ.g ω (B.a α σ) - Real.sin θ * φ.g ω (B.b α σ)) + 2 * Real.sin θ * Real.cos θ * B.m σ

theorem jump_meas (α β : κ) : Measurable fun q : S × S => B.jump q.1 q.2 α β :=
  (B.cov_meas.comp (((B.a_meas α).comp measurable_fst).prodMk ((B.a_meas β).comp measurable_snd))).sub
    (B.cov_meas.comp (((B.b_meas α).comp measurable_fst).prodMk ((B.b_meas β).comp measurable_snd)))

theorem jump_le (σ σ' : S) (α β : κ) : |B.jump σ σ' α β| ≤ 2 * B.v := by
  refine (abs_sub _ _).trans ?_
  rw [two_mul]
  exact add_le_add (B.cov_le _ _) (B.cov_le _ _)

theorem pair_meas (θ : ℝ) : Measurable fun q : Ω × (S × S) => B.pair θ q.1 q.2.1 q.2.2 := by
  have h1 : Measurable fun q : Ω × (S × S) => (q.1, q.2.1) := measurable_fst.prodMk measurable_snd.fst
  have h2 : Measurable fun q : Ω × (S × S) => (q.1, q.2.2) := measurable_fst.prodMk measurable_snd.snd
  exact Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ =>
    (((B.at_meas θ (B.f1_meas α)).comp h1).mul ((B.jump_meas α β).comp measurable_snd)).mul ((B.at_meas θ (B.f1_meas β)).comp h2)

theorem self_meas (θ : ℝ) : Measurable fun q : Ω × S => B.self θ q.1 q.2 :=
  (Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ =>
    ((B.jump_meas α β).comp (measurable_snd.prodMk measurable_snd)).mul (B.at_meas θ (B.f2_meas α β))).add ((B.m_meas.comp measurable_snd).const_mul 2)

theorem slope_meas (θ : ℝ) : Measurable fun q : Ω × S => B.slope θ q.1 q.2 :=
  (Finset.measurable_fun_sum _ fun α _ => (B.at_meas θ (B.f1_meas α)).mul
    (((φ.meas.comp (measurable_fst.prodMk ((B.a_meas α).comp measurable_snd))).const_mul _).sub
      ((φ.meas.comp (measurable_fst.prodMk ((B.b_meas α).comp measurable_snd))).const_mul _))).add ((B.m_meas.comp measurable_snd).const_mul _)

/-- A crude bound for the term of a pair. -/
def cap : ℝ := Fintype.card κ * (Fintype.card κ * (B.L * (2 * B.v) * B.L))

theorem pair_le (θ : ℝ) (ω : Ω) (σ σ' : S) : |B.pair θ ω σ σ'| ≤ B.cap := by
  have q (α β : κ) : |B.f1 α ω σ (B.X θ ω σ) * B.jump σ σ' α β * B.f1 β ω σ' (B.X θ ω σ')| ≤ B.L * (2 * B.v) * B.L := by
    rw [abs_mul, abs_mul]
    have h := B.jump_le σ σ' α β
    exact mul_le_mul (mul_le_mul (B.f1_le _ _ _ _) h (abs_nonneg _) B.L0) (B.f1_le _ _ _ _) (abs_nonneg _) (mul_nonneg B.L0 ((abs_nonneg _).trans h))
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => q α β)).trans (le_of_eq ?_))
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, cap]

instance (θ : ℝ) (ω : Ω) : IsZeroOrProbabilityMeasure ((B.at' θ).gibbs ω) := by unfold Energy.gibbs; infer_instance

theorem gibbs_bdd (θ : ℝ) (ω : Ω) {F : S → ℝ} (hF : Measurable F) {C : ℝ} (hC : ∀ σ, |F σ| ≤ C) : Integrable F ((B.at' θ).gibbs ω) :=
  Integrable.of_bound hF.aestronglyMeasurable C (Eventually.of_forall hC)

theorem pair_at (θ : ℝ) (ω : Ω) (σ : S) : Measurable (B.pair θ ω σ) := by
  have m : Measurable fun x : S => ((ω, (σ, x)) : Ω × (S × S)) := measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have c := (B.pair_meas θ).comp m
  exact c
end Blend
end Projection.Gibbs
#print axioms Projection.Gibbs.Blend.gibbs_bdd
#print axioms Projection.Gibbs.Blend.pair_le
