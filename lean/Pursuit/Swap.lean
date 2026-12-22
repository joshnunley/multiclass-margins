import Pursuit.Averages
import Mathlib.Analysis.Calculus.MeanValue
/-! **Small and bounded drifts.** If the two inputs have equal covariances at one state, the change of
an average is controlled by the mean difference of the covariances at two replicas. If the terms of
the drift are bounded, averages of nonnegative functions change by a bounded factor. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs

/-- A Gronwall bound to the right. -/
theorem grow_right {g : ℝ → ℝ} {c a b : ℝ} (hg : Continuous g) (hc : 0 ≤ c) (hab : a ≤ b) (h : ∀ x ∈ Icc a b, g x ≤ g a + c * ∫ y in a..x, g y) :
    g b ≤ Real.exp (c * (b - a)) * g a := by
  set F : ℝ → ℝ := fun x => Real.exp (-(c * (x - a))) * (g a + c * ∫ y in a..x, g y) with hF
  have d (x : ℝ) : HasDerivAt F (Real.exp (-(c * (x - a))) * (-c) * (g a + c * ∫ y in a..x, g y) + Real.exp (-(c * (x - a))) * (c * g x)) x := by
    have e1 : HasDerivAt (fun x => Real.exp (-(c * (x - a)))) (Real.exp (-(c * (x - a))) * (-c)) x := by
      have := (((hasDerivAt_id x).sub_const a).const_mul c).neg.exp
      simpa using this
    have e2 : HasDerivAt (fun x => g a + c * ∫ y in a..x, g y) (c * g x) x :=
      ((intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _) (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt).const_mul c).const_add _
    exact e1.mul e2
  have m : AntitoneOn F (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) (fun x _ => (d x).continuousAt.continuousWithinAt) (fun x _ => (d x).differentiableAt.differentiableWithinAt) fun x hx => ?_
    rw [interior_Icc] at hx
    rw [(d x).deriv]
    have k := h x ⟨hx.1.le, hx.2.le⟩
    have p := Real.exp_pos (-(c * (x - a)))
    have q : Real.exp (-(c * (x - a))) * (-c) * (g a + c * ∫ y in a..x, g y) + Real.exp (-(c * (x - a))) * (c * g x) = Real.exp (-(c * (x - a))) * (c * (g x - (g a + c * ∫ y in a..x, g y))) := by ring
    rw [q]
    exact mul_nonpos_of_nonneg_of_nonpos p.le (mul_nonpos_of_nonneg_of_nonpos hc (by linarith))
  have k := m (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [hF, sub_self, mul_zero, neg_zero, Real.exp_zero, one_mul, intervalIntegral.integral_same, add_zero] at k
  have l := h b (right_mem_Icc.mpr hab)
  have p := Real.exp_pos (c * (b - a))
  rw [Real.exp_neg, inv_mul_le_iff₀ p] at k
  exact l.trans k

variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G]
namespace Blend
variable {κ : Type} [Fintype κ] (B : Blend φ G κ) {n : ℕ} {Ψ : (Fin n → S) → ℝ} {C : ℝ}

/-- The size of the difference of the covariances at two states. -/
def gap (σ σ' : S) : ℝ := ∑ α, ∑ β, |B.jump σ σ' α β|

theorem gap_nonneg (σ σ' : S) : 0 ≤ B.gap σ σ' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem gap_meas : Measurable fun q : S × S => B.gap q.1 q.2 :=
  Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (B.jump_meas α β).abs

theorem gap_le (σ σ' : S) : |B.gap σ σ'| ≤ Fintype.card κ * (Fintype.card κ * (2 * B.v)) := by
  rw [abs_of_nonneg (B.gap_nonneg _ _), gap]
  refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => B.jump_le σ σ' α β).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- The mean difference of the covariances at two replicas. -/
def off (θ : ℝ) : ℝ := (B.at' θ).av 2 fun _ s => B.gap (s 0) (s 1)

theorem off_meas : Measurable (Function.uncurry fun (_ : Ω) (s : Fin 2 → S) => B.gap (s 0) (s 1)) := by
  have c := B.gap_meas.comp (((measurable_pi_apply 0).comp measurable_snd).prodMk ((measurable_pi_apply 1).comp measurable_snd) : Measurable fun q : Ω × (Fin 2 → S) => (q.2 0, q.2 1))
  exact c

theorem off_nonneg (θ : ℝ) : 0 ≤ B.off θ := (B.at' θ).av_nonneg fun _ _ => B.gap_nonneg _ _

theorem pair_gap (θ : ℝ) (ω : Ω) (σ σ' : S) : |B.pair θ ω σ σ'| ≤ B.L ^ 2 * B.gap σ σ' := by
  rw [pair, gap, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => ?_)
  rw [abs_mul, abs_mul]
  have a := mul_le_mul (B.f1_le α ω σ (B.X θ ω σ)) (B.f1_le β ω σ' (B.X θ ω σ')) (abs_nonneg _) B.L0
  calc _ = (|B.f1 α ω σ (B.X θ ω σ)| * |B.f1 β ω σ' (B.X θ ω σ')|) * |B.jump σ σ' α β| := by ring
    _ ≤ (B.L * B.L) * |B.jump σ σ' α β| := mul_le_mul_of_nonneg_right a (abs_nonneg _)
    _ = _ := by ring

/-- The two inputs have the same covariance at one state, and there is no correction. -/
structure Even : Prop where
  jump : ∀ σ α β, B.jump σ σ α β = 0
  m : ∀ σ, B.m σ = 0

variable {B}
theorem Even.self (h : B.Even) (θ : ℝ) (ω : Ω) (σ : S) : B.self θ ω σ = 0 := by simp [Blend.self, h.jump, h.m]

theorem Even.gap (h : B.Even) (σ : S) : B.gap σ σ = 0 := by simp [Blend.gap, h.jump]

variable (B)
theorem push_meas (θ : ℝ) (l : Fin n) : Measurable fun p : Ω × (Fin n → S) => B.push θ p.1 p.2 l := by
  have pl : Measurable fun p : Ω × (Fin n → S) => (p.1, p.2 l) := measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)
  have h1 := (B.self_meas θ).comp pl
  have h2 (l' : Fin n) := (B.pair_meas θ).comp (measurable_fst.prodMk (((measurable_pi_apply l).comp measurable_snd).prodMk ((measurable_pi_apply l').comp measurable_snd)) : Measurable fun p : Ω × (Fin n → S) => (p.1, (p.2 l, p.2 l')))
  have h3 := (B.next_meas θ).comp pl
  simp only [Function.comp_def] at h1 h2 h3
  exact (h1.add (Finset.measurable_fun_sum _ fun l' _ => h2 l')).sub (h3.const_mul _)

/-- Another replica against the mean difference. -/
def after (θ : ℝ) (ω : Ω) (σ : S) : ℝ := ∫ σ', B.gap σ σ' ∂(B.at' θ).gibbs ω

theorem after_meas (θ : ℝ) : Measurable fun q : Ω × S => B.after θ q.1 q.2 := by
  have m : Measurable fun p : (Ω × S) × S => B.gap p.1.2 p.2 := by
    have h2 : Measurable fun p : (Ω × S) × S => (p.1.2, p.2) := measurable_fst.snd.prodMk measurable_snd
    have c := B.gap_meas.comp h2
    simp only [Function.comp_def] at c
    exact c
  exact (B.at' θ).over_meas (g := fun p => B.gap p.1.2 p.2) m

theorem after_le (θ : ℝ) (ω : Ω) (σ : S) : |B.after θ ω σ| ≤ Fintype.card κ * (Fintype.card κ * (2 * B.v)) := by
  exact (B.at' θ).over_le ((abs_nonneg _).trans (B.gap_le σ σ)) (B.gap_le σ) ω

theorem next_after (θ : ℝ) (ω : Ω) (σ : S) : |B.next θ ω σ| ≤ B.L ^ 2 * B.after θ ω σ := by
  have m : Measurable (B.gap σ) := by
    have h2 : Measurable fun x : S => (σ, x) := measurable_const.prodMk measurable_id
    have c := B.gap_meas.comp h2
    simp only [Function.comp_def] at c
    exact c
  have i : Integrable (fun σ' => B.L ^ 2 * B.gap σ σ') ((B.at' θ).gibbs ω) := (B.gibbs_bdd θ ω m (B.gap_le σ)).const_mul _
  have k : ‖B.next θ ω σ‖ ≤ ∫ σ', B.L ^ 2 * B.gap σ σ' ∂(B.at' θ).gibbs ω := norm_integral_le_of_norm_le i (Eventually.of_forall fun σ' => B.pair_gap θ ω σ σ')
  rw [integral_const_mul] at k
  exact k

variable {B}
/-- The mean size of one term. -/
theorem Even.push_av (h : B.Even) (θ : ℝ) (l : Fin n) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) :
    |(B.at' θ).av n fun ω s => Ψ s * B.push θ ω s l| ≤ C * (2 * n * (B.L ^ 2 * B.off θ)) := by
  classical
  obtain ⟨σ₀⟩ : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne G (Measure.eq_zero_of_isEmpty G)
  have : Nonempty S := ⟨σ₀⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => σ₀)
  set K : ℝ := Fintype.card κ * (Fintype.card κ * (2 * B.v)) with hK
  have K0 : 0 ≤ K := (abs_nonneg _).trans (B.gap_le σ₀ σ₀)
  have L2 : 0 ≤ B.L ^ 2 := sq_nonneg _
  let F : Ω → (Fin n → S) → ℝ := fun ω s => (∑ l', B.gap (s l) (s l')) + n * B.after θ ω (s l)
  have m1 (l' : Fin n) : Measurable (Function.uncurry fun (_ : Ω) (s : Fin n → S) => B.gap (s l) (s l')) := by
    have c := B.gap_meas.comp (((measurable_pi_apply l).comp measurable_snd).prodMk ((measurable_pi_apply l').comp measurable_snd) : Measurable fun q : Ω × (Fin n → S) => (q.2 l, q.2 l'))
    exact c
  have m2 : Measurable (Function.uncurry fun (ω : Ω) (s : Fin n → S) => B.after θ ω (s l)) := by
    have c := (B.after_meas θ).comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd) : Measurable fun q : Ω × (Fin n → S) => (q.1, q.2 l))
    exact c
  have mF : Measurable (Function.uncurry F) := (Finset.measurable_fun_sum _ fun l' _ => m1 l').add (m2.const_mul _)
  have bs (ω : Ω) (s : Fin n → S) : |∑ l', B.gap (s l) (s l')| ≤ n * K := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l' _ => B.gap_le (s l) (s l')).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have ba (ω : Ω) (s : Fin n → S) : |(n:ℝ) * B.after θ ω (s l)| ≤ n * K := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    exact mul_le_mul_of_nonneg_left (B.after_le θ ω (s l)) (Nat.cast_nonneg n)
  have bF (ω s) : |F ω s| ≤ n * K + n * K := (abs_add_le _ _).trans (add_le_add (bs ω s) (ba ω s))
  have p (ω : Ω) (s : Fin n → S) : |Ψ s * B.push θ ω s l| ≤ (C * B.L ^ 2) * F ω s := by
    rw [abs_mul, mul_assoc]
    refine mul_le_mul (hC s) ?_ (abs_nonneg _) C0
    rw [push, h.self, zero_add, mul_add, Finset.mul_sum]
    refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l' _ => B.pair_gap θ ω _ _)) ?_)
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
    calc (n:ℝ) * |B.next θ ω (s l)| ≤ n * (B.L ^ 2 * B.after θ ω (s l)) := mul_le_mul_of_nonneg_left (B.next_after θ ω _) (Nat.cast_nonneg n)
      _ = _ := by ring
  have mp : Measurable (Function.uncurry fun ω s => Ψ s * B.push θ ω s l) := (Ψm.comp measurable_snd).mul (B.push_meas θ l)
  have bp (ω s) : |Ψ s * B.push θ ω s l| ≤ C * B.L ^ 2 * (n * K + n * K) := (p ω s).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (bF ω s)) (mul_nonneg C0 L2))
  refine ((B.at' θ).av_abs mp bp).trans ?_
  have mc : Measurable (Function.uncurry fun ω s => (C * B.L ^ 2) * F ω s) := mF.const_mul _
  refine ((B.at' θ).av_mono (Φ := fun ω s => |Ψ s * B.push θ ω s l|) mp.abs (C := C * B.L ^ 2 * (n * K + n * K)) (fun ω s => by rw [abs_abs]; exact bp ω s) mc
    (C' := C * B.L ^ 2 * (n * K + n * K)) (fun ω s => by
      rw [abs_mul, abs_of_nonneg (mul_nonneg C0 L2)]
      exact mul_le_mul_of_nonneg_left (bF ω s) (mul_nonneg C0 L2)) p).trans ?_
  rw [Energy.av_mul]
  have a1 : (B.at' θ).av n (fun ω s => ∑ l', B.gap (s l) (s l')) ≤ n * B.off θ := by
    rw [(B.at' θ).av_sum Finset.univ (F := fun l' (_ : Ω) s => B.gap (s l) (s l')) m1 fun l' ω s => B.gap_le (s l) (s l')]
    have q (l' : Fin n) : (B.at' θ).av n (fun _ s => B.gap (s l) (s l')) ≤ B.off θ := by
      by_cases e : l = l'
      · subst e
        simp only [h.gap]
        rw [(B.at' θ).av_const]
        exact B.off_nonneg θ
      · have inj : Function.Injective (![l, l'] : Fin 2 → Fin n) := by
          intro a b
          fin_cases a <;> fin_cases b <;> simp [e, Ne.symm e]
        have := (B.at' θ).av_some inj B.off_meas
        exact le_of_eq this
    refine (Finset.sum_le_sum fun l' _ => q l').trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have a2 : (B.at' θ).av n (fun ω s => B.after θ ω (s l)) = B.off θ :=
    (B.at' θ).av_next l (g := fun _ σ σ' => B.gap σ σ') (B.gap_meas.comp measurable_snd) fun _ σ σ' => B.gap_le σ σ'
  have a3 : (B.at' θ).av n F = (B.at' θ).av n (fun ω s => ∑ l', B.gap (s l) (s l')) + n * B.off θ := by
    rw [← a2, ← Energy.av_mul]
    exact (B.at' θ).av_add (Finset.measurable_fun_sum _ fun l' _ => m1 l') bs (m2.const_mul _) ba
  rw [a3]
  calc C * B.L ^ 2 * _ ≤ C * B.L ^ 2 * (n * B.off θ + n * B.off θ) := mul_le_mul_of_nonneg_left (add_le_add a1 le_rfl) (mul_nonneg C0 L2)
    _ = _ := by ring

theorem Even.drift_le (h : B.Even) (θ : ℝ) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) : |B.drift Ψ θ| ≤ 4 * n * (n + 1) * (C * (B.L ^ 2 * B.off θ)) := by
  obtain ⟨σ₀⟩ : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne G (Measure.eq_zero_of_isEmpty G)
  have : Nonempty S := ⟨σ₀⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => σ₀)
  have O0 := mul_nonneg C0 (mul_nonneg (sq_nonneg B.L) (B.off_nonneg θ))
  have Ψm' : Measurable fun s : Fin (n + 1) → S => Ψ fun j => s j.castSucc := Ψm.comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  have a1 : |∑ l, (B.at' θ).av n fun ω s => Ψ s * B.push θ ω s l| ≤ n * (C * (2 * n * (B.L ^ 2 * B.off θ))) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => h.push_av θ l Ψm hC).trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have a2 := h.push_av θ (Fin.last n) Ψm' fun s => hC _
  have sc : |Real.sin θ * Real.cos θ| ≤ 1 := by
    rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)
  rw [drift, abs_mul]
  refine (mul_le_of_le_one_left (abs_nonneg _) sc).trans ((abs_sub _ _).trans ?_)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_mul, abs_of_nonneg n0]
  refine (add_le_add a1 (mul_le_mul_of_nonneg_left a2 n0)).trans ?_
  push_cast
  nlinarith [mul_nonneg n0 O0]

/-- **Exchange of two inputs with almost equal covariances.** -/
theorem Even.level_near (h : B.Even) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) {θ₁ θ₂ D : ℝ} (h12 : θ₁ ≤ θ₂) (hD : ∀ θ ∈ Icc θ₁ θ₂, B.off θ ≤ D) :
    |B.level Ψ θ₂ - B.level Ψ θ₁| ≤ 4 * n * (n + 1) * (C * (B.L ^ 2 * D)) * (θ₂ - θ₁) := by
  obtain ⟨σ₀⟩ : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne G (Measure.eq_zero_of_isEmpty G)
  have : Nonempty S := ⟨σ₀⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => σ₀)
  rw [(B.total Ψm hC h12).2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂) (f := B.drift Ψ) (C := 4 * n * (n + 1) * (C * (B.L ^ 2 * D))) fun θ hθ => by
    rw [uIoc_of_le h12] at hθ
    refine (h.drift_le θ Ψm hC).trans ?_
    have := hD θ (Ioc_subset_Icc_self hθ)
    gcongr
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at this

theorem Even.free_near (h : B.Even) {θ₁ θ₂ D : ℝ} (h12 : θ₁ ≤ θ₂) (hD : ∀ θ ∈ Icc θ₁ θ₂, B.off θ ≤ D) :
    |∫ ω, (B.free θ₂ ω - B.free θ₁ ω) ∂φ.P| ≤ 2 * (B.L ^ 2 * D) * (θ₂ - θ₁) := by
  have : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne G (Measure.eq_zero_of_isEmpty G)
  rw [(B.free_total h12).2.2]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := θ₁) (b := θ₂) (f := fun θ => Real.sin θ * Real.cos θ * (B.at' θ).av 1 fun ω s => B.push θ ω s 0) (C := 2 * (B.L ^ 2 * D)) fun θ hθ => by
    rw [uIoc_of_le h12] at hθ
    have p := h.push_av θ (0 : Fin 1) (Ψ := fun _ => 1) measurable_const (C := 1) fun _ => by simp
    simp only [one_mul, Nat.cast_one, mul_one] at p
    rw [Real.norm_eq_abs, abs_mul]
    have sc : |Real.sin θ * Real.cos θ| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)
    refine (mul_le_of_le_one_left (abs_nonneg _) sc).trans (p.trans ?_)
    have := hD θ (Ioc_subset_Icc_self hθ)
    gcongr
  rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h12)] at this

variable (B)
/-- With a bounded potential the averages at two angles are comparable. -/
theorem off_compare {b : ℝ} (hb : ∀ ω σ x, |B.f ω σ x| ≤ b) (hm : ∀ σ, B.m σ = 0) (θ θ₀ : ℝ) : B.off θ ≤ Real.exp (8 * b) * B.off θ₀ := by
  have c := Energy.av_compare (B.at' θ) (B.at' θ₀) (B := 2 * b) (fun ω σ => by
    change |B.E θ ω σ - B.E θ₀ ω σ| ≤ _
    have e : B.E θ ω σ - B.E θ₀ ω σ = B.pot θ ω σ - B.pot θ₀ ω σ := by simp only [E, hm]; ring
    rw [e, two_mul]
    exact (abs_sub _ _).trans (add_le_add (hb _ _ _) (hb _ _ _))) (n := 2) (Φ := fun _ s => B.gap (s 0) (s 1)) B.off_meas (fun _ s => B.gap_le (s 0) (s 1)) fun _ _ => B.gap_nonneg _ _
  refine c.trans (le_of_eq ?_)
  rw [off]
  congr 2
  push_cast; ring

/-- **Bounded terms change averages of nonnegative functions by a bounded factor.** -/
theorem level_grow (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) (h0 : ∀ s, 0 ≤ Ψ s) {K : ℝ} (hK : 0 ≤ K) (h1 : ∀ θ ω (s : Fin n → S) l, |B.push θ ω s l| ≤ K)
    (h2 : ∀ θ ω (s : Fin (n + 1) → S) l, |B.push θ ω s l| ≤ K) (θ₁ θ₂ : ℝ) : B.level Ψ θ₂ ≤ Real.exp (2 * n * K * |θ₂ - θ₁|) * B.level Ψ θ₁ := by
  obtain ⟨σ₀⟩ : Nonempty S := by
    by_contra hn
    rw [not_nonempty_iff] at hn
    exact NeZero.ne G (Measure.eq_zero_of_isEmpty G)
  have : Nonempty S := ⟨σ₀⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => σ₀)
  have n0 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  have Ψm' : Measurable fun s : Fin (n + 1) → S => Ψ fun j => s j.castSucc := Ψm.comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  have mΨ : Measurable (Function.uncurry fun (_ : Ω) (s : Fin n → S) => Ψ s) := Ψm.comp measurable_snd
  have mΨ' : Measurable (Function.uncurry fun (_ : Ω) (s : Fin (n + 1) → S) => Ψ fun j => s j.castSucc) := Ψm'.comp measurable_snd
  have t1 (θ : ℝ) (l : Fin n) : |(B.at' θ).av n fun ω s => Ψ s * B.push θ ω s l| ≤ K * B.level Ψ θ := by
    have mp : Measurable (Function.uncurry fun ω s => Ψ s * B.push θ ω s l) := mΨ.mul (B.push_meas θ l)
    have bp (ω s) : |Ψ s * B.push θ ω s l| ≤ K * Ψ s := by
      rw [abs_mul, abs_of_nonneg (h0 s), mul_comm]; exact mul_le_mul_of_nonneg_right (h1 θ ω s l) (h0 s)
    have bp' (ω s) : |Ψ s * B.push θ ω s l| ≤ K * C := (bp ω s).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC s)) hK)
    refine ((B.at' θ).av_abs mp bp').trans (((B.at' θ).av_mono (Φ := fun ω s => |Ψ s * B.push θ ω s l|) (Φ' := fun _ s => K * Ψ s) mp.abs (C := K * C) (fun ω s => by rw [abs_abs]; exact bp' ω s) (mΨ.const_mul K)
      (C' := K * C) (fun ω s => by rw [abs_mul, abs_of_nonneg hK]; exact mul_le_mul_of_nonneg_left (hC s) hK) bp).trans (le_of_eq ?_))
    rw [Energy.av_mul]; rfl
  have t2 (θ : ℝ) : |(B.at' θ).av (n + 1) fun ω s => Ψ (fun j => s j.castSucc) * B.push θ ω s (Fin.last n)| ≤ K * B.level Ψ θ := by
    have mp : Measurable (Function.uncurry fun ω s => Ψ (fun j => s j.castSucc) * B.push θ ω s (Fin.last n)) := mΨ'.mul (B.push_meas θ (Fin.last n))
    have bp (ω) (s : Fin (n + 1) → S) : |Ψ (fun j => s j.castSucc) * B.push θ ω s (Fin.last n)| ≤ K * Ψ fun j => s j.castSucc := by
      rw [abs_mul, abs_of_nonneg (h0 _), mul_comm]; exact mul_le_mul_of_nonneg_right (h2 θ ω s _) (h0 _)
    have bp' (ω) (s : Fin (n + 1) → S) : |Ψ (fun j => s j.castSucc) * B.push θ ω s (Fin.last n)| ≤ K * C := (bp ω s).trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hC _)) hK)
    refine ((B.at' θ).av_abs mp bp').trans (((B.at' θ).av_mono (Φ := fun ω s => |Ψ (fun j => s j.castSucc) * B.push θ ω s (Fin.last n)|) (Φ' := fun _ s => K * Ψ fun j => s j.castSucc) mp.abs (C := K * C) (fun ω s => by rw [abs_abs]; exact bp' ω s) (mΨ'.const_mul K)
      (C' := K * C) (fun ω s => by rw [abs_mul, abs_of_nonneg hK]; exact mul_le_mul_of_nonneg_left (hC _) hK) bp).trans (le_of_eq ?_))
    rw [Energy.av_mul]
    congr 1
    exact (B.at' θ).av_some (Fin.castSucc_injective n) mΨ
  have L0 (θ) : 0 ≤ B.level Ψ θ := (B.at' θ).av_nonneg fun _ s => h0 s
  have LC (θ) : B.level Ψ θ ≤ C := (le_abs_self _).trans ((B.at' θ).av_le mΨ fun _ s => hC s)
  have dr (θ) : |B.drift Ψ θ| ≤ 2 * n * K * B.level Ψ θ := by
    have sc : |Real.sin θ * Real.cos θ| ≤ 1 := by
      rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)
    rw [drift, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) sc).trans ((abs_sub _ _).trans ?_)
    rw [abs_mul, abs_of_nonneg n0]
    have a1 : |∑ l, (B.at' θ).av n fun ω s => Ψ s * B.push θ ω s l| ≤ n * (K * B.level Ψ θ) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => t1 θ l).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (add_le_add a1 (mul_le_mul_of_nonneg_left (t2 θ) n0)).trans (le_of_eq (by ring))
  set c : ℝ := 2 * n * K with hc
  have c0 : 0 ≤ c := by positivity
  have lip : LipschitzWith ⟨c * C, mul_nonneg c0 C0⟩ (B.level Ψ) := LipschitzWith.of_le_add_mul _ fun x y => by
    have key {x y : ℝ} (h : x ≤ y) : |B.level Ψ y - B.level Ψ x| ≤ c * C * (y - x) := by
      rw [(B.total Ψm hC h).2]
      have := intervalIntegral.norm_integral_le_of_norm_le_const (a := x) (b := y) (f := B.drift Ψ) (C := c * C) fun θ _ => (dr θ).trans (mul_le_mul_of_nonneg_left (LC θ) c0)
      rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr h)] at this
    rw [Real.dist_eq]
    change B.level Ψ x ≤ B.level Ψ y + c * C * |x - y|
    rcases le_total x y with h | h
    · have := (abs_le.mp (key h)).1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]; linarith
    · have := (abs_le.mp (key h)).2
      rw [abs_of_nonneg (sub_nonneg.mpr h)]; linarith
  have ct := lip.continuous
  have step {x y : ℝ} (h : x ≤ y) : |B.level Ψ y - B.level Ψ x| ≤ c * ∫ t in x..y, B.level Ψ t := by
    rw [(B.total Ψm hC h).2, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.norm_integral_le_of_norm_le (f := B.drift Ψ) h (Eventually.of_forall fun t _ => dr t) ((ct.const_mul c).intervalIntegrable _ _)
  rcases le_total θ₁ θ₂ with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact grow_right ct c0 h fun x hx => by linarith [(abs_le.mp (step hx.1)).2]
  · have r := grow_right (g := fun x => B.level Ψ (θ₁ + θ₂ - x)) (c := c) (a := θ₂) (b := θ₁) (ct.comp (continuous_const.sub continuous_id)) c0 h fun x hx => by
      have s := step (x := θ₁ + θ₂ - x) (y := θ₁) (by linarith [hx.1])
      have e : ∫ t in θ₂..x, B.level Ψ (θ₁ + θ₂ - t) = ∫ t in (θ₁ + θ₂ - x)..θ₁, B.level Ψ t := by
        rw [intervalIntegral.integral_comp_sub_left (fun t => B.level Ψ t)]
        congr 1; ring
      rw [e, show θ₁ + θ₂ - θ₂ = θ₁ by ring]
      linarith [(abs_le.mp s).1]
    simp only [show θ₁ + θ₂ - θ₂ = θ₁ by ring, show θ₁ + θ₂ - θ₁ = θ₂ by ring] at r
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
end Blend
end Projection.Gibbs
#print axioms Projection.Gibbs.grow_right
#print axioms Projection.Gibbs.Blend.Even.level_near
#print axioms Projection.Gibbs.Blend.Even.free_near
#print axioms Projection.Gibbs.Blend.off_compare
#print axioms Projection.Gibbs.Blend.level_grow
