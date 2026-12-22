import Pursuit.BlendFlow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Constructions.Pi
/-! **The total change along the exchange.** The mean over the disorder changes by the integral of an
explicit drift, which contains only the difference of the two covariances. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G]

namespace Energy
variable (e : Energy φ G) {n : ℕ}

/-- Averages of integrable functions of the disorder and the replicas. -/
theorem av_int {Φ : Ω → (Fin n → S) → ℝ} (h : Integrable (fun p : Ω × (Fin n → S) => e.W n p * Φ p.1 p.2) (ref φ G n)) :
    Integrable (fun ω => ∫ s, Φ ω s ∂(Measure.pi fun _ : Fin n => e.gibbs ω)) φ.P := by
  refine h.integral_prod_left.congr ?_
  filter_upwards [e.fin] with ω hω
  exact Fine.pi_integral e hω _
end Energy

namespace Blend
variable {κ : Type} [Fintype κ] (B : Blend φ G κ) {n : ℕ} {Ψ : (Fin n → S) → ℝ} {C : ℝ}

/-- The term of one replica. -/
def push (θ : ℝ) (ω : Ω) (s : Fin n → S) (l : Fin n) : ℝ := B.self θ ω (s l) + ∑ l', B.pair θ ω (s l) (s l') - n * B.next θ ω (s l)

/-- The drift. -/
def drift (Ψ : (Fin n → S) → ℝ) (θ : ℝ) : ℝ :=
  Real.sin θ * Real.cos θ * (∑ l, (B.at' θ).av n (fun ω s => Ψ s * B.push θ ω s l) - n * (B.at' θ).av (n + 1) fun ω s => Ψ (fun j => s j.castSucc) * B.push θ ω s (Fin.last n))

/-- The mean over the disorder. -/
def level (Ψ : (Fin n → S) → ℝ) (θ : ℝ) : ℝ := (B.at' θ).av n fun _ => Ψ

omit [SigmaFinite G] [NeZero G] in
theorem nice : ∀ᵐ ω ∂φ.P, B.Nice ω := B.env

theorem Nice.level_eq {ω : Ω} (h : B.Nice ω) (θ : ℝ) : ∫ s, Ψ s ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω) = B.avg Ψ θ ω := h.avg_eq B Ψ θ

theorem level_avg (θ : ℝ) : B.level Ψ θ = ∫ ω, B.avg Ψ θ ω ∂φ.P := integral_congr_ae (B.nice.mono fun _ h => h.level_eq B θ)

/-- The replicas with one more. -/
theorem split_last {μ : Measure S} [IsProbabilityMeasure μ] (F : (Fin n → S) → ℝ) (g : S → ℝ) :
    ∫ s : Fin (n + 1) → S, F (fun j => s j.castSucc) * g (s (Fin.last n)) ∂(Measure.pi fun _ => μ) = (∫ s, F s ∂(Measure.pi fun _ : Fin n => μ)) * ∫ σ, g σ ∂μ := by
  have e := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n)
  have h := e.integral_comp (MeasurableEquiv.measurableEmbedding _) fun q : S × (Fin n → S) => g q.1 * F q.2
  rw [integral_prod_mul] at h
  rw [mul_comm (∫ s, F s ∂(Measure.pi fun _ : Fin n => μ)), ← h]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  change F (fun j => s j.castSucc) * g (s (Fin.last n)) = g (s (Fin.last n)) * F fun j => s ((Fin.last n).succAbove j)
  simp only [Fin.succAbove_last]
  exact mul_comm _ _

omit [SigmaFinite G] [NeZero G] in
theorem slope_at (θ : ℝ) (ω : Ω) : Measurable (B.slope θ ω) := by
  have c := (B.slope_meas θ).comp ((measurable_const (a := ω)).prodMk measurable_id)
  exact c

variable [Nonempty S]

/-- One slope, averaged. -/
theorem part_av (θ : ℝ) (l : Fin n) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) :
    Integrable (fun ω => ∫ s, Ψ s * B.slope θ ω (s l) ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω)) φ.P ∧
      ∫ ω, ∫ s, Ψ s * B.slope θ ω (s l) ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω) ∂φ.P =
        Real.sin θ * Real.cos θ * (B.at' θ).av n (fun ω s => Ψ s * B.push θ ω s l) := by
  obtain ⟨i, h⟩ := B.parts θ l Ψm hC
  refine ⟨(B.at' θ).av_int (Φ := fun ω s => Ψ s * B.slope θ ω (s l)) i, ?_⟩
  have a := (B.at' θ).av_eq (Φ := fun ω s => Ψ s * B.slope θ ω (s l)) i
  have pl : Measurable fun p : Ω × (Fin n → S) => (p.1, p.2 l) := measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)
  have pm : Measurable fun p : Ω × (Fin n → S) => B.push θ p.1 p.2 l := by
    have h1 := (B.self_meas θ).comp pl
    have h2 (l' : Fin n) := (B.pair_meas θ).comp (measurable_fst.prodMk (((measurable_pi_apply l).comp measurable_snd).prodMk ((measurable_pi_apply l').comp measurable_snd)) : Measurable fun p : Ω × (Fin n → S) => (p.1, (p.2 l, p.2 l')))
    have h3 := (B.next_meas θ).comp pl
    simp only [Function.comp_def] at h1 h2 h3
    exact (h1.add (Finset.measurable_fun_sum _ fun l' _ => h2 l')).sub (h3.const_mul _)
  have sb (ω σ) : |B.self θ ω σ| ≤ Fintype.card κ * (Fintype.card κ * (2 * B.v * B.L)) + 2 * B.L := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · have k (α β : κ) : |B.jump σ σ α β * B.f2 α β ω σ (B.X θ ω σ)| ≤ 2 * B.v * B.L := by
        rw [abs_mul]
        have h := B.jump_le σ σ α β
        exact mul_le_mul h (B.f2_le _ _ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans h)
      have k' (α : κ) : |∑ β, B.jump σ σ α β * B.f2 α β ω σ (B.X θ ω σ)| ≤ Fintype.card κ * (2 * B.v * B.L) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun β _ => k α β).trans (le_of_eq ?_))
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => k' α).trans (le_of_eq ?_))
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    · rw [abs_mul, abs_two]; exact mul_le_mul_of_nonneg_left (B.m_le σ) zero_le_two
  have pb (p : Ω × (Fin n → S)) : |B.push θ p.1 p.2 l| ≤ (Fintype.card κ * (Fintype.card κ * (2 * B.v * B.L)) + 2 * B.L) + n * B.cap + n * B.cap := by
    refine (abs_sub _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add (sb _ _) ?_)) ?_)
    · refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l' _ => B.pair_le θ p.1 (p.2 l) (p.2 l')).trans (le_of_eq ?_))
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left (B.next_le θ p.1 (p.2 l)) (Nat.cast_nonneg n)
  have j := (B.at' θ).int_bdd (Φ := fun p : Ω × (Fin n → S) => Ψ p.2 * B.push θ p.1 p.2 l) ((Ψm.comp measurable_snd).mul pm) (B := C * ((Fintype.card κ * (Fintype.card κ * (2 * B.v * B.L)) + 2 * B.L) + n * B.cap + n * B.cap)) fun p => by
    rw [abs_mul]
    exact mul_le_mul (hC _) (pb p) (abs_nonneg _) ((abs_nonneg _).trans (hC p.2))
  have b := (B.at' θ).av_eq (Φ := fun ω s => Ψ s * B.push θ ω s l) j
  change (B.at' θ).av n (fun ω s => Ψ s * B.slope θ ω (s l)) = _
  rw [← a, ← b]
  exact h

/-- The mean absolute slope at almost every disorder. -/
theorem part_abs (θ : ℝ) (l : Fin n) : Integrable (fun ω => ∫ s, |B.slope θ ω (s l)| ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω)) φ.P ∧
    ∫ ω, ∫ s, |B.slope θ ω (s l)| ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω) ∂φ.P ≤ B.wide n ∧
    ∀ᵐ ω ∂φ.P, Integrable (fun s => B.slope θ ω (s l)) (Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω) := by
  obtain ⟨i, h⟩ := B.slope_abs θ l (n := n)
  refine ⟨(B.at' θ).av_int (Φ := fun ω s => |B.slope θ ω (s l)|) i, ?_, ?_⟩
  · have a := (B.at' θ).av_eq (Φ := fun ω s => |B.slope θ ω (s l)|) i
    rw [a] at h
    exact h
  · filter_upwards [B.nice, i.prod_right_ae] with ω hω k
    have f := hω.fine B θ
    have m : Measurable fun s : Fin n → S => ENNReal.ofReal ((B.at' θ).W n (ω, s)) := ((B.at' θ).W_meas.comp measurable_prodMk_left).ennreal_ofReal
    rw [← f.pi (B.at' θ), integrable_withDensity_iff_integrable_smul' m (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have ms : Measurable fun s : Fin n → S => B.slope θ ω (s l) := (B.slope_at θ ω).comp (measurable_pi_apply l)
    refine k.mono' (m.ennreal_toReal.smul ms).aestronglyMeasurable (Eventually.of_forall fun s => ?_)
    rw [smul_eq_mul, norm_mul, ENNReal.toReal_ofReal ((B.at' θ).W_nonneg _), Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ((B.at' θ).W_nonneg _)]

/-- The derivative in terms of Gibbs averages. -/
theorem rise_eq (θ : ℝ) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) : ∀ᵐ ω ∂φ.P, B.rise Ψ θ ω =
    ∑ l, ∫ s, Ψ s * B.slope θ ω (s l) ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω) -
      n * ∫ s : Fin (n + 1) → S, Ψ (fun j => s j.castSucc) * B.slope θ ω (s (Fin.last n)) ∂(Measure.pi fun _ => (B.at' θ).gibbs ω) := by
  filter_upwards [B.nice, ae_all_iff.mpr fun l => (B.part_abs θ l (n := n)).2.2] with ω h i
  have := (h.fine B θ).prob
  rw [split_last, rise, h.level_eq B, B.one_eq]
  congr 1
  rw [← integral_finsetSum, h.avg_eq B, num']
  · congr 1
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp only [← Finset.mul_sum]; ring
  · intro l _
    exact (i l).bdd_mul (c := C) Ψm.aestronglyMeasurable (Eventually.of_forall hC)

/-- **The mean of the derivative is the drift**, and its absolute mean is bounded uniformly in the angle. -/
theorem rise_mean (θ : ℝ) (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) :
    Integrable (B.rise Ψ θ) φ.P ∧ ∫ ω, B.rise Ψ θ ω ∂φ.P = B.drift Ψ θ ∧ ∫ ω, |B.rise Ψ θ ω| ∂φ.P ≤ n * (C * B.wide n) + n * (C * B.wide (n + 1)) := by
  have Ψm' : Measurable fun s : Fin (n + 1) → S => Ψ fun j => s j.castSucc := Ψm.comp (measurable_pi_lambda _ fun j => measurable_pi_apply _)
  have h1 (l : Fin n) := B.part_av θ l Ψm hC
  have h2 := B.part_av θ (Fin.last n) Ψm' fun s => hC _
  have i1 : Integrable (fun ω => ∑ l, ∫ s, Ψ s * B.slope θ ω (s l) ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω)) φ.P := integrable_finsetSum _ fun l _ => (h1 l).1
  have e := B.rise_eq θ Ψm hC
  refine ⟨(i1.sub (h2.1.const_mul (n:ℝ))).congr (e.mono fun ω h => h.symm), ?_, ?_⟩
  · rw [integral_congr_ae e, integral_sub i1 (h2.1.const_mul (n:ℝ)), integral_finsetSum _ fun l _ => (h1 l).1, integral_const_mul, h2.2, Finset.sum_congr rfl fun l _ => (h1 l).2, drift, ← Finset.mul_sum]
    ring
  · obtain ⟨σ₀⟩ := ‹Nonempty S›
    have C0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => σ₀)
    have q {m : ℕ} (F : (Fin m → S) → ℝ) (hF : ∀ s, |F s| ≤ C) (l : Fin m) : ∀ᵐ ω ∂φ.P, |∫ s, F s * B.slope θ ω (s l) ∂(Measure.pi fun _ : Fin m => (B.at' θ).gibbs ω)| ≤
        C * ∫ s, |B.slope θ ω (s l)| ∂(Measure.pi fun _ : Fin m => (B.at' θ).gibbs ω) := by
      filter_upwards [(B.part_abs θ l).2.2] with ω i
      rw [← integral_const_mul]
      refine (abs_integral_le_integral_abs).trans (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (i.abs.const_mul C) (Eventually.of_forall fun s => ?_))
      simp only [abs_mul]
      exact mul_le_mul_of_nonneg_right (hF s) (abs_nonneg _)
    have b1 (l : Fin n) := B.part_abs θ l (n := n)
    have b2 := B.part_abs θ (Fin.last n)
    set u : Ω → ℝ := fun ω => ∑ l, C * ∫ s, |B.slope θ ω (s l)| ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω) +
      n * (C * ∫ s : Fin (n + 1) → S, |B.slope θ ω (s (Fin.last n))| ∂(Measure.pi fun _ => (B.at' θ).gibbs ω)) with hu
    have j1 : Integrable (fun ω => ∑ l, C * ∫ s, |B.slope θ ω (s l)| ∂(Measure.pi fun _ : Fin n => (B.at' θ).gibbs ω)) φ.P := integrable_finsetSum _ fun l _ => (b1 l).1.const_mul C
    have j2 : Integrable (fun ω => n * (C * ∫ s : Fin (n + 1) → S, |B.slope θ ω (s (Fin.last n))| ∂(Measure.pi fun _ => (B.at' θ).gibbs ω))) φ.P := (b2.1.const_mul C).const_mul _
    have le : ∀ᵐ ω ∂φ.P, |B.rise Ψ θ ω| ≤ u ω := by
      filter_upwards [e, ae_all_iff.mpr fun l => q Ψ hC l, q (fun s : Fin (n + 1) → S => Ψ fun j => s j.castSucc) (fun s => hC _) (Fin.last n)] with ω h k1 k2
      rw [h]
      refine (abs_sub _ _).trans (add_le_add ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => k1 l)) ?_)
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
      exact mul_le_mul_of_nonneg_left k2 (Nat.cast_nonneg n)
    refine (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (j1.add j2) le).trans ?_
    simp only [Pi.add_apply]
    rw [integral_add j1 j2, integral_finsetSum _ fun l _ => (b1 l).1.const_mul C, integral_const_mul, integral_const_mul]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left b2.2.1 C0) (Nat.cast_nonneg n))
    refine (Finset.sum_le_sum fun l _ => (integral_const_mul C _).le.trans (mul_le_mul_of_nonneg_left (b1 l).2.1 C0)).trans (le_of_eq ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The total change of an average.** -/
theorem total (Ψm : Measurable Ψ) (hC : ∀ s, |Ψ s| ≤ C) {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) :
    IntervalIntegrable (B.drift Ψ) volume θ₁ θ₂ ∧ B.level Ψ θ₂ - B.level Ψ θ₁ = ∫ θ in θ₁..θ₂, B.drift Ψ θ := by
  set K := n * (C * B.wide n) + n * (C * B.wide (n + 1)) with hK
  set ν : Measure ℝ := volume.restrict (Ioc θ₁ θ₂) with hl
  have rm := B.rise_meas Ψm
  have I : Integrable (fun q : ℝ × Ω => B.rise Ψ q.1 q.2) (ν.prod φ.P) := by
    refine (integrable_prod_iff rm.aestronglyMeasurable).mpr ⟨Eventually.of_forall fun θ => (B.rise_mean θ Ψm hC).1, ?_⟩
    refine (integrable_const K).mono' rm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (B.rise_mean θ Ψm hC).2.2
  have d : IntervalIntegrable (B.drift Ψ) volume θ₁ θ₂ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12]
    exact I.integral_prod_left.congr (Eventually.of_forall fun θ => (B.rise_mean θ Ψm hC).2.1)
  refine ⟨d, ?_⟩
  have av (θ : ℝ) : Integrable (B.avg Ψ θ) φ.P := by
    refine ((B.at' θ).av_int (Φ := fun _ => Ψ) ((B.at' θ).int_bdd (Ψm.comp measurable_snd) fun p => hC p.2)).congr (B.nice.mono fun _ h => h.level_eq B θ)
  rw [B.level_avg, B.level_avg, ← integral_sub (av θ₂) (av θ₁), intervalIntegral.integral_of_le h12]
  have f : ∀ᵐ ω ∂φ.P, B.avg Ψ θ₂ ω - B.avg Ψ θ₁ ω = ∫ θ, B.rise Ψ θ ω ∂ν := by
    filter_upwards [B.nice, I.prod_left_ae] with ω h i
    rw [hl, ← intervalIntegral.integral_of_le h12]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => h.avg_deriv B Ψm hC θ) ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr i)).symm
  rw [integral_congr_ae f, ← integral_integral_swap I]
  exact integral_congr_ae (Eventually.of_forall fun θ => (B.rise_mean θ Ψm hC).2.1)

/-- The log normalizer. -/
def free (θ : ℝ) (ω : Ω) : ℝ := Real.log (B.tot θ ω)

/-- **The total change of the mean log normalizer.** -/
theorem free_total {θ₁ θ₂ : ℝ} (h12 : θ₁ ≤ θ₂) : Integrable (fun ω => B.free θ₂ ω - B.free θ₁ ω) φ.P ∧
    IntervalIntegrable (fun θ => Real.sin θ * Real.cos θ * (B.at' θ).av 1 fun ω s => B.push θ ω s 0) volume θ₁ θ₂ ∧
    ∫ ω, (B.free θ₂ ω - B.free θ₁ ω) ∂φ.P = ∫ θ in θ₁..θ₂, Real.sin θ * Real.cos θ * (B.at' θ).av 1 fun ω s => B.push θ ω s 0 := by
  set ν : Measure ℝ := volume.restrict (Ioc θ₁ θ₂) with hl
  have rm : Measurable fun q : ℝ × Ω => B.tot' q.1 q.2 / B.tot q.1 q.2 := B.tot'_meas.div B.tot_meas
  have pr {μ : Measure S} [IsProbabilityMeasure μ] (g : S → ℝ) : ∫ s : Fin 1 → S, g (s 0) ∂(Measure.pi fun _ => μ) = ∫ σ, g σ ∂μ := by
    have e := split_last (n := 0) (μ := μ) (fun _ => 1) g
    simpa using e
  have eq (θ : ℝ) : ∀ᵐ ω ∂φ.P, B.tot' θ ω / B.tot θ ω = ∫ s, 1 * B.slope θ ω (s 0) ∂(Measure.pi fun _ : Fin 1 => (B.at' θ).gibbs ω) := B.nice.mono fun ω h => by
    have := (h.fine B θ).prob
    simp only [one_mul]
    rw [pr, B.one_eq]; rfl
  have ab (θ : ℝ) : ∀ᵐ ω ∂φ.P, |B.tot' θ ω / B.tot θ ω| ≤ ∫ s, |B.slope θ ω (s 0)| ∂(Measure.pi fun _ : Fin 1 => (B.at' θ).gibbs ω) := (eq θ).mono fun ω h => by
    rw [h]; simp only [one_mul]; exact abs_integral_le_integral_abs
  have p1 (θ : ℝ) := B.part_av (n := 1) θ 0 (Ψ := fun _ => 1) measurable_const (C := 1) fun _ => by simp
  have p2 (θ : ℝ) := B.part_abs θ (0 : Fin 1)
  have m1 (θ : ℝ) : Integrable (fun ω => B.tot' θ ω / B.tot θ ω) φ.P := (p1 θ).1.congr ((eq θ).mono fun _ h => h.symm)
  have v1 (θ : ℝ) : ∫ ω, B.tot' θ ω / B.tot θ ω ∂φ.P = Real.sin θ * Real.cos θ * (B.at' θ).av 1 fun ω s => B.push θ ω s 0 := by
    rw [integral_congr_ae (eq θ), (p1 θ).2]; simp only [one_mul]
  have I : Integrable (fun q : ℝ × Ω => B.tot' q.1 q.2 / B.tot q.1 q.2) (ν.prod φ.P) := by
    refine (integrable_prod_iff rm.aestronglyMeasurable).mpr ⟨Eventually.of_forall m1, ?_⟩
    refine (integrable_const (B.wide 1)).mono' rm.aestronglyMeasurable.norm.integral_prod_right' (Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    exact (integral_mono_of_nonneg (Eventually.of_forall fun _ => abs_nonneg _) (p2 θ).1 (ab θ)).trans (p2 θ).2.1
  have f : ∀ᵐ ω ∂φ.P, B.free θ₂ ω - B.free θ₁ ω = ∫ θ, B.tot' θ ω / B.tot θ ω ∂ν := by
    filter_upwards [B.nice, I.prod_left_ae] with ω h i
    rw [hl, ← intervalIntegral.integral_of_le h12]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun θ => B.free θ ω) (fun θ _ => (h.tot_deriv B θ).log (h.tot_pos B θ).ne') ((intervalIntegrable_iff_integrableOn_Ioc_of_le h12).mpr i)).symm
  refine ⟨I.integral_prod_right.congr (f.mono fun _ h => h.symm), ?_, ?_⟩
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h12]
    exact I.integral_prod_left.congr (Eventually.of_forall v1)
  · rw [integral_congr_ae f, ← integral_integral_swap I, intervalIntegral.integral_of_le h12]
    exact integral_congr_ae (Eventually.of_forall v1)
end Blend
end Projection.Gibbs
#print axioms Projection.Gibbs.Blend.total
#print axioms Projection.Gibbs.Blend.free_total
