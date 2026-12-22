import Pursuit.Replicas
import Pursuit.Thermostat
/-! **One kernel of the perturbation.** The Gaussian identity for several replicas, with an error
controlled by the distance of the field from its disorder average. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G] {n : ℕ}

namespace Energy
variable (e : Energy φ G)

/-- The average over the disorder and `n` replicas. -/
def av (n : ℕ) (Φ : Ω → (Fin n → S) → ℝ) : ℝ := ∫ ω, ∫ s, Φ ω s ∂(Measure.pi fun _ : Fin n => e.gibbs ω) ∂φ.P

theorem av_eq {Φ : Ω → (Fin n → S) → ℝ} (h : Integrable (fun p : Ω × (Fin n → S) => e.W n p * Φ p.1 p.2) (ref φ G n)) :
    ∫ p, e.W n p * Φ p.1 p.2 ∂ref φ G n = e.av n Φ := by
  rw [ref] at h ⊢
  rw [integral_prod _ h, av]
  refine integral_congr_ae ?_
  filter_upwards [e.fin] with ω hω
  exact Fine.pi_integral e hω _

theorem int_bdd {Φ : Ω × (Fin n → S) → ℝ} (m : Measurable Φ) {B : ℝ} (hB : ∀ p, |Φ p| ≤ B) :
    Integrable (fun p => e.W n p * Φ p) (ref φ G n) := by
  refine (e.W_int.mul_const B).mono' (e.W_meas.mul m).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (e.W_nonneg p)]
  exact mul_le_mul_of_nonneg_left (hB p) (e.W_nonneg p)
end Energy

/-- A field that enters the energy linearly, in a direction chosen by the replica. -/
structure Probe (φ : Field Ω T) (G : Measure S) where
  H : Ω → S → ℝ
  meas : Measurable (Function.uncurry H)
  τ : S → T
  τ_meas : Measurable τ
  cov : T → T → ℝ
  cov_meas : Measurable (Function.uncurry cov)
  v : ℝ
  diag : ∀ σ, cov (τ σ) (τ σ) = v
  cov_le : ∀ t u, |cov t u| ≤ v
  size_le : ∀ t, φ.size t ≤ v
  add : ∀ ε t ω u, φ.g (φ.move ε t ω) u = φ.g ω u + ε * cov t u
  calm : ∀ ε t ω σ, H (φ.move ε t ω) σ = H ω σ
  dom : ∀ᵐ ω ∂φ.P, Dom G (H ω) fun σ => φ.g ω (τ σ)

namespace Probe
variable (p : Probe φ G)

/-- The linear term. -/
def g (ω : Ω) (σ : S) : ℝ := φ.g ω (p.τ σ)

omit [SigmaFinite G] [NeZero G] in
theorem g_meas : Measurable (Function.uncurry p.g) := φ.meas.comp (measurable_fst.prodMk (p.τ_meas.comp measurable_snd))

/-- The energy at strength `x`. -/
def energy (x : ℝ) : Energy φ G where
  E ω σ := p.H ω σ + x * p.g ω σ
  meas := p.meas.add (p.g_meas.const_mul x)
  D ε _ t σ := ε * (x * p.cov t (p.τ σ))
  D_meas ε := ((p.cov_meas.comp (measurable_fst.snd.prodMk (p.τ_meas.comp measurable_snd))).const_mul x).const_mul ε
  D' _ t σ := x * p.cov t (p.τ σ)
  D'_meas := (p.cov_meas.comp (measurable_fst.snd.prodMk (p.τ_meas.comp measurable_snd))).const_mul x
  rate := |x| * p.v
  step ε t ω σ := by rw [p.calm, g, p.add, g]; ring
  lip ω t σ ε ε' _ _ := by
    rw [← sub_mul, abs_mul, abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (p.cov_le _ _) (abs_nonneg _)) (abs_nonneg _)
  der ω t σ := by simpa using (hasDerivAt_id (0:ℝ)).mul_const (x * p.cov t (p.τ σ))
  fin := p.dom.mono fun ω h => h x

omit [SigmaFinite G] [NeZero G] in
theorem gibbs_eq (x : ℝ) (ω : Ω) : (p.energy x).gibbs ω = law G (p.H ω) (p.g ω) x := rfl

/-- The average of the covariance with a new replica. -/
def next (x : ℝ) (ω : Ω) (σ : S) : ℝ := ∫ σ', p.cov (p.τ σ) (p.τ σ') ∂law G (p.H ω) (p.g ω) x

/-- The error in the identity for the replica `i` and the observable `f`. -/
def gap (x : ℝ) (i : Fin n) (f : (Fin n → S) → ℝ) : ℝ :=
  (n:ℝ) * (p.energy x).av n (fun ω s => f s * p.next x ω (s i)) -
    ((p.energy x).av n (fun _ s => f s) * (p.energy x).av 1 (fun ω s => p.next x ω (s 0)) +
      ∑ j : Fin n, if i = j then 0 else (p.energy x).av n (fun _ s => f s * p.cov (p.τ (s i)) (p.τ (s j))))

variable [Nonempty S]

omit [NeZero G] [Nonempty S] in
theorem next_meas (x : ℝ) : Measurable fun q : Ω × S => p.next x q.1 q.2 := by
  refine tilt_meas (A := Ω × S) (E := fun q σ => p.H q.1 σ + x * p.g q.1 σ) (f := fun q σ => p.cov (p.τ q.2) (p.τ σ)) ?_ ?_
  · exact (p.meas.comp (measurable_fst.fst.prodMk measurable_snd)).add ((p.g_meas.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul x)
  · exact p.cov_meas.comp ((p.τ_meas.comp measurable_fst.snd).prodMk (p.τ_meas.comp measurable_snd))

omit [NeZero G] [Nonempty S] in
theorem next_at (x : ℝ) (i : Fin n) : Measurable fun q : Ω × (Fin n → S) => p.next x q.1 (q.2 i) := by
  have m : Measurable fun q : Ω × (Fin n → S) => (q.1, q.2 i) := measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
  exact Measurable.comp (g := fun q : Ω × S => p.next x q.1 q.2) (f := fun q : Ω × (Fin n → S) => (q.1, q.2 i)) (p.next_meas x) m

omit [SigmaFinite G] [NeZero G] in
theorem v_nonneg : 0 ≤ p.v := (abs_nonneg _).trans (p.cov_le (p.τ (Classical.arbitrary S)) (p.τ (Classical.arbitrary S)))

omit [SigmaFinite G] [NeZero G] in
theorem next_le (x : ℝ) (ω : Ω) (σ : S) : |p.next x ω σ| ≤ p.v := by
  have : IsZeroOrProbabilityMeasure (law G (p.H ω) (p.g ω) x) := by unfold law; infer_instance
  have h : ‖p.next x ω σ‖ ≤ p.v * (law G (p.H ω) (p.g ω) x).real univ := norm_integral_le_of_norm_le_const (Eventually.of_forall fun σ' => p.cov_le _ _)
  exact h.trans (mul_le_of_le_one_right p.v_nonneg measureReal_le_one)

omit [SigmaFinite G] [NeZero G] [Nonempty S] in
theorem slope_sum (x : ℝ) (i : Fin n) (ω : Ω) (s : Fin n → S) :
    ∑ j, (p.energy x).D' ω (p.τ (s i)) (s j) - n * (p.energy x).J (ω, p.τ (s i)) =
      x * (p.v + (∑ j : Fin n, if i = j then 0 else p.cov (p.τ (s i)) (p.τ (s j))) - n * p.next x ω (s i)) := by
  have j1 : (p.energy x).J (ω, p.τ (s i)) = x * p.next x ω (s i) := by
    change ∫ σ, x * p.cov (p.τ (s i)) (p.τ σ) ∂_ = _
    rw [integral_const_mul]; rfl
  have j2 : ∑ j, (p.energy x).D' ω (p.τ (s i)) (s j) = x * (p.v + ∑ j : Fin n, if i = j then 0 else p.cov (p.τ (s i)) (p.τ (s j))) := by
    change ∑ j, x * p.cov (p.τ (s i)) (p.τ (s j)) = _
    rw [← Finset.mul_sum, ← p.diag (s i)]
    congr 1
    have : p.cov (p.τ (s i)) (p.τ (s i)) = ∑ j : Fin n, if i = j then p.cov (p.τ (s i)) (p.τ (s j)) else 0 := by simp
    rw [this, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  rw [j1, j2]; ring

omit [SigmaFinite G] [NeZero G] [Nonempty S] in
theorem gather {X : Type} [MeasurableSpace X] {μ : Measure X} {w a c : X → ℝ} {b : Fin n → X → ℝ} (i : Fin n) (x v N : ℝ)
    (h1 : Integrable (fun q => w q * a q) μ) (h2 : ∀ j, Integrable (fun q => w q * (a q * b j q)) μ) (h3 : Integrable (fun q => w q * (a q * c q)) μ) :
    ∫ q, w q * (0 + a q * (x * (v + (∑ j : Fin n, if i = j then 0 else b j q) - N * c q))) ∂μ =
      x * (v * ∫ q, w q * a q ∂μ + (∑ j : Fin n, if i = j then 0 else ∫ q, w q * (a q * b j q) ∂μ) - N * ∫ q, w q * (a q * c q) ∂μ) := by
  have e (q : X) : w q * (0 + a q * (x * (v + (∑ j : Fin n, if i = j then 0 else b j q) - N * c q))) =
      x * (v * (w q * a q) + (∑ j : Fin n, if i = j then 0 else w q * (a q * b j q)) - N * (w q * (a q * c q))) := by
    have : (∑ j : Fin n, if i = j then 0 else w q * (a q * b j q)) = w q * (a q * ∑ j : Fin n, if i = j then 0 else b j q) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
    rw [this]; ring
  have i0 (j : Fin n) : Integrable (fun q => if i = j then 0 else w q * (a q * b j q)) μ := by
    split_ifs
    · exact integrable_zero _ _ _
    · exact h2 j
  have i4 : Integrable (fun q => ∑ j : Fin n, if i = j then 0 else w q * (a q * b j q)) μ := integrable_finsetSum _ fun j _ => i0 j
  have i5 : Integrable (fun q => v * (w q * a q) + ∑ j : Fin n, if i = j then 0 else w q * (a q * b j q)) μ := (h1.const_mul _).add i4
  simp_rw [e]
  rw [integral_const_mul, integral_sub i5 (h3.const_mul _), integral_add (h1.const_mul _) i4, integral_const_mul, integral_const_mul,
    integral_finsetSum _ fun j _ => i0 j]
  congr 3
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- **The exact identity.** -/
theorem exact (x : ℝ) (i : Fin n) {f : (Fin n → S) → ℝ} (fm : Measurable f) {B : ℝ} (hB : ∀ s, |f s| ≤ B) :
    Integrable (fun q : Ω × (Fin n → S) => (p.energy x).W n q * (f q.2 * p.g q.1 (q.2 i))) (Energy.ref φ G n) ∧
    (p.energy x).av n (fun ω s => f s * p.g ω (s i)) =
      x * (p.v * (p.energy x).av n (fun _ s => f s) + (∑ j : Fin n, if i = j then 0 else (p.energy x).av n (fun _ s => f s * p.cov (p.τ (s i)) (p.τ (s j)))) -
        n * (p.energy x).av n (fun ω s => f s * p.next x ω (s i))) := by
  have : Nonempty T := ⟨p.τ (Classical.arbitrary S)⟩
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => Classical.arbitrary S)
  have tm : Measurable fun s : Fin n → S => p.τ (s i) := p.τ_meas.comp (measurable_pi_apply i)
  have fm' : Measurable fun q : Ω × (Fin n → S) => f q.2 := fm.comp measurable_snd
  obtain ⟨a, -, c⟩ := (p.energy x).replica_parts (t := fun s : Fin n → S => p.τ (s i)) p.size_le tm (F := fun q => f q.2) (F' := fun _ => 0) (B := B) (L := 0)
    fm' measurable_const (fun q => hB q.2) (fun q ε ε' _ _ => by simp [Field.act]) (fun q => by simpa [Field.act] using hasDerivAt_const (0:ℝ) (f q.2))
  refine ⟨a, ?_⟩
  have cm (j : Fin n) : Measurable fun q : Ω × (Fin n → S) => f q.2 * p.cov (p.τ (q.2 i)) (p.τ (q.2 j)) :=
    fm'.mul (p.cov_meas.comp ((p.τ_meas.comp ((measurable_pi_apply i).comp measurable_snd)).prodMk (p.τ_meas.comp ((measurable_pi_apply j).comp measurable_snd))))
  have nm : Measurable fun q : Ω × (Fin n → S) => f q.2 * p.next x q.1 (q.2 i) :=
    fm'.mul (p.next_at x i)
  have b2 (j : Fin n) (q : Ω × (Fin n → S)) : |f q.2 * p.cov (p.τ (q.2 i)) (p.τ (q.2 j))| ≤ B * p.v := by
    rw [abs_mul]; exact mul_le_mul (hB _) (p.cov_le _ _) (abs_nonneg _) B0
  have b3 (q : Ω × (Fin n → S)) : |f q.2 * p.next x q.1 (q.2 i)| ≤ B * p.v := by
    rw [abs_mul]; exact mul_le_mul (hB _) (p.next_le x _ _) (abs_nonneg _) B0
  have i1 : Integrable (fun q : Ω × (Fin n → S) => (p.energy x).W n q * f q.2) (Energy.ref φ G n) := (p.energy x).int_bdd fm' (fun q => hB q.2)
  have i2 (j : Fin n) : Integrable (fun q : Ω × (Fin n → S) => (p.energy x).W n q * (f q.2 * p.cov (p.τ (q.2 i)) (p.τ (q.2 j)))) (Energy.ref φ G n) :=
    (p.energy x).int_bdd (cm j) (b2 j)
  have i3 : Integrable (fun q : Ω × (Fin n → S) => (p.energy x).W n q * (f q.2 * p.next x q.1 (q.2 i))) (Energy.ref φ G n) := (p.energy x).int_bdd nm b3
  have l := (p.energy x).av_eq (Φ := fun ω s => f s * p.g ω (s i)) a
  have r1 := (p.energy x).av_eq (Φ := fun _ s => f s) i1
  have r2 (j : Fin n) := (p.energy x).av_eq (Φ := fun _ s => f s * p.cov (p.τ (s i)) (p.τ (s j))) (i2 j)
  have r3 := (p.energy x).av_eq (Φ := fun ω s => f s * p.next x ω (s i)) i3
  have m := gather (w := (p.energy x).W n) (a := fun q => f q.2) (b := fun j q => p.cov (p.τ (q.2 i)) (p.τ (q.2 j))) (c := fun q => p.next x q.1 (q.2 i)) i x p.v n i1 i2 i3
  rw [← l, ← r1, ← r3]
  simp_rw [← r2]
  refine c.trans ((integral_congr_ae (Eventually.of_forall fun q => ?_)).trans m)
  exact congrArg (fun y => (p.energy x).W n q * (0 + f q.2 * y)) (p.slope_sum x i q.1 q.2)

omit [SigmaFinite G] [Nonempty S] in
/-- One replica out of `n`. -/
theorem one_of (x : ℝ) {ω : Ω} (h : Dom G (p.H ω) (p.g ω)) (i : Fin n) (ψ : S → ℝ≥0∞) (hψ : Measurable ψ) :
    ∫⁻ s, ψ (s i) ∂(Measure.pi fun _ : Fin n => (p.energy x).gibbs ω) = ∫⁻ σ, ψ σ ∂law G (p.H ω) (p.g ω) x := by
  have : IsProbabilityMeasure ((p.energy x).gibbs ω) := h.prob x
  exact (measurePreserving_eval (fun _ : Fin n => (p.energy x).gibbs ω) i).lintegral_comp hψ

omit [SigmaFinite G] [Nonempty S] in
theorem one_mean (x : ℝ) {ω : Ω} (h : Dom G (p.H ω) (p.g ω)) :
    ∫ s, p.g ω (s 0) ∂(Measure.pi fun _ : Fin 1 => (p.energy x).gibbs ω) = mean G (p.H ω) (p.g ω) x := by
  have : IsProbabilityMeasure ((p.energy x).gibbs ω) := h.prob x
  have m : Measurable (p.g ω) := p.g_meas.comp measurable_prodMk_left
  exact (integral_map (measurable_pi_apply 0).aemeasurable m.aestronglyMeasurable).symm.trans
    (by rw [(measurePreserving_eval (fun _ : Fin 1 => (p.energy x).gibbs ω) 0).map_eq]; rfl)

/-- The disorder average of the field, from the identity with one replica. -/
theorem total (x : ℝ) : Integrable (fun ω => mean G (p.H ω) (p.g ω) x) φ.P ∧
    ∫ ω, mean G (p.H ω) (p.g ω) x ∂φ.P = x * (p.v - (p.energy x).av 1 (fun ω s => p.next x ω (s 0))) := by
  obtain ⟨a, b⟩ := p.exact x (0 : Fin 1) (f := fun _ => 1) measurable_const (B := 1) (fun _ => by simp)
  have o : (p.energy x).av 1 (fun _ _ => 1) = 1 := by
    rw [Energy.av, integral_congr_ae (g := fun _ => (1:ℝ))]
    · simp
    · filter_upwards [p.dom] with ω h
      have : IsProbabilityMeasure ((p.energy x).gibbs ω) := h.prob x
      simp
  have c : (p.energy x).av 1 (fun ω s => 1 * p.g ω (s 0)) = ∫ ω, mean G (p.H ω) (p.g ω) x ∂φ.P := by
    refine integral_congr_ae ?_
    filter_upwards [p.dom] with ω h
    simp only [one_mul]
    exact p.one_mean x h
  refine ⟨?_, ?_⟩
  · rw [Energy.ref] at a
    refine a.integral_prod_left.congr ?_
    filter_upwards [p.dom] with ω h
    have t := Energy.Fine.pi_integral (n := 1) (p.energy x) (h x) (fun s => 1 * p.g ω (s 0))
    rw [t]
    simp only [one_mul]
    exact p.one_mean x h
  · rw [← c, b, o]
    simp

/-- **The error in the identity.** -/
theorem gap_le (x : ℝ) (i : Fin n) {f : (Fin n → S) → ℝ} (fm : Measurable f) {B : ℝ} (hB : ∀ s, |f s| ≤ B) :
    ENNReal.ofReal (|x| * |p.gap x i f|) ≤ ENNReal.ofReal B * drift φ.P G p.H p.g x := by
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB fun _ => Classical.arbitrary S)
  obtain ⟨a, b⟩ := p.exact x i fm hB
  set m := ∫ ω, mean G (p.H ω) (p.g ω) x ∂φ.P with hm
  have fm' : Measurable fun q : Ω × (Fin n → S) => f q.2 := fm.comp measurable_snd
  have i1 : Integrable (fun q : Ω × (Fin n → S) => (p.energy x).W n q * f q.2) (Energy.ref φ G n) := (p.energy x).int_bdd fm' (fun q => hB q.2)
  have l := (p.energy x).av_eq (Φ := fun ω s => f s * p.g ω (s i)) a
  have r1 := (p.energy x).av_eq (Φ := fun _ s => f s) i1
  have i2 : Integrable (fun q : Ω × (Fin n → S) => (p.energy x).W n q * (f q.2 * (p.g q.1 (q.2 i) - m))) (Energy.ref φ G n) := by
    refine (a.sub (i1.mul_const m)).congr (Eventually.of_forall fun q => ?_)
    simp only [Pi.sub_apply]; ring
  have r2 := (p.energy x).av_eq (Φ := fun ω s => f s * (p.g ω (s i) - m)) i2
  have d : (p.energy x).av n (fun ω s => f s * (p.g ω (s i) - m)) = -(x * p.gap x i f) := by
    have e : (p.energy x).av n (fun ω s => f s * (p.g ω (s i) - m)) =
        (p.energy x).av n (fun ω s => f s * p.g ω (s i)) - (p.energy x).av n (fun _ s => f s) * m := by
      rw [← r2, ← l, ← r1, ← integral_mul_const, ← integral_sub a (i1.mul_const m)]
      refine integral_congr_ae (Eventually.of_forall fun q => ?_)
      simp only; ring
    rw [e, b, hm, (p.total x).2, gap]; ring
  rw [← abs_mul, ← abs_neg, ← d, ← Real.enorm_eq_ofReal_abs, Energy.av]
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  have gm (ω : Ω) : Measurable fun σ => ENNReal.ofReal |p.g ω σ - m| :=
    (((p.g_meas.comp measurable_prodMk_left).sub_const m).abs).ennreal_ofReal
  rw [drift, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [p.dom] with ω h
  refine (enorm_integral_le_lintegral_enorm _).trans ?_
  rw [← lintegral_const_mul _ (gm ω), ← p.one_of x h i _ ((gm ω).const_mul _)]
  refine lintegral_mono fun s => ?_
  rw [Real.enorm_eq_ofReal_abs, abs_mul, ENNReal.ofReal_mul (abs_nonneg _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (hB s)) _
end Probe
end Projection.Gibbs
#print axioms Projection.Gibbs.Probe.exact
#print axioms Projection.Gibbs.Probe.gap_le
