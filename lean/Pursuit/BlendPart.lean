import Pursuit.Blend
/-! **The mean slope of the exchange.** Integration by parts in both inputs. The mixed terms cancel and
the difference of the covariances remains. The absolute slope has a bounded mean, uniformly in the angle. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G]

namespace Energy
variable (e : Energy φ G) {n : ℕ}

theorem W_one : ∫ p, e.W n p ∂ref φ G n = 1 := by
  have h := e.av_eq (n := n) (Φ := fun _ _ => 1) (e.int_bdd measurable_const (B := 1) fun _ => by simp)
  simp only [mul_one] at h
  rw [h, av]
  have q : ∀ᵐ ω ∂φ.P, ∫ _s : Fin n → S, (1:ℝ) ∂(Measure.pi fun _ : Fin n => e.gibbs ω) = 1 := e.fin.mono fun ω h => by
    have := Fine.prob e h
    simp
  rw [integral_congr_ae q]
  simp

/-- **Exponential moments of the field** under the Gibbs average. -/
theorem exp_moment {v : ℝ} (hc : ∀ u, φ.size u ≤ v) {t : (Fin n → S) → T} (ht : Measurable t) {ε : ℝ} (hε : |ε| ≤ 1) :
    Integrable (fun p => e.W n p * Real.exp (ε * φ.g p.1 (t p.2))) (ref φ G n) ∧
      ∫ p, e.W n p * Real.exp (ε * φ.g p.1 (t p.2)) ∂ref φ G n ≤ Real.exp (v / 2 + 2 * n * e.rate * |ε|) := by
  have gm : Measurable fun p : Ω × (Fin n → S) => φ.g p.1 (t p.2) := φ.at_meas ht
  have ε2 : |ε| ≤ 2 := hε.trans (by norm_num)
  have wa : ∀ᵐ p ∂ref φ G n, e.W n (φ.act t ε p) ≤ Real.exp (2 * n * e.rate * |ε|) * e.W n p := by
    filter_upwards [e.fine_ref] with p h
    rw [Fine.W_act e h ε2, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (e.W_nonneg p)
    have := Fine.Y_lip e (t := t) h ε2 (ε' := 0) (by norm_num)
    rw [Fine.Y_zero e h, sub_zero, sub_zero] at this
    exact (le_abs_self _).trans this
  have i1 : Integrable (fun p => e.W n (φ.act t ε p)) (ref φ G n) := by
    refine (e.W_int.const_mul (Real.exp (2 * n * e.rate * |ε|))).mono' (e.W_meas.comp (φ.act_meas ht ε)).aestronglyMeasurable ?_
    filter_upwards [wa] with p hp
    rwa [Real.norm_eq_abs, abs_of_nonneg (e.W_nonneg _)]
  have i2 := (φ.skew_integrable (Measure.pi fun _ : Fin n => G) ht ε e.W_meas).mp i1
  have s : ∫ p, φ.dens t ε p * e.W n p ∂ref φ G n = ∫ p, e.W n (φ.act t ε p) ∂ref φ G n := (φ.skew_integral (Measure.pi fun _ : Fin n => G) ht ε e.W_meas).symm
  have low (p : Ω × (Fin n → S)) : e.W n p * Real.exp (ε * φ.g p.1 (t p.2)) ≤ Real.exp (v / 2) * (φ.dens t ε p * e.W n p) := by
    rw [← mul_assoc, mul_comm (e.W n p)]
    refine mul_le_mul_of_nonneg_right ?_ (e.W_nonneg p)
    rw [Field.dens, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have a : ε ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hε
    have b := φ.size_nonneg (t p.2)
    have c := hc (t p.2)
    nlinarith [mul_le_mul_of_nonneg_right a b]
  have i3 : Integrable (fun p => e.W n p * Real.exp (ε * φ.g p.1 (t p.2))) (ref φ G n) := by
    refine (i2.const_mul (Real.exp (v / 2))).mono' (e.W_meas.mul (gm.const_mul ε).exp).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (e.W_nonneg p) (Real.exp_pos _).le)]
    exact low p
  refine ⟨i3, (integral_mono i3 (i2.const_mul _) low).trans ?_⟩
  rw [integral_const_mul, s, Real.exp_add]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (integral_mono_ae i1 (e.W_int.const_mul _) wa).trans ?_
  change ∫ p, _ * e.W n p ∂ref φ G n ≤ _
  rw [integral_const_mul, e.W_one, mul_one]

/-- The mean absolute size of the field. -/
theorem abs_moment [Nonempty S] [Nonempty T] {v : ℝ} (hc : ∀ u, φ.size u ≤ v) {t : (Fin n → S) → T} (ht : Measurable t) :
    Integrable (fun p => e.W n p * |φ.g p.1 (t p.2)|) (ref φ G n) ∧
      ∫ p, e.W n p * |φ.g p.1 (t p.2)| ∂ref φ G n ≤ 2 * Real.exp (v / 2 + 2 * n * e.rate) := by
  have gm : Measurable fun p : Ω × (Fin n → S) => φ.g p.1 (t p.2) := φ.at_meas ht
  obtain ⟨i1, h1⟩ := e.exp_moment hc ht (ε := 1) (by norm_num)
  obtain ⟨i2, h2⟩ := e.exp_moment hc ht (ε := -1) (by norm_num)
  have low (p : Ω × (Fin n → S)) : e.W n p * |φ.g p.1 (t p.2)| ≤ e.W n p * Real.exp (1 * φ.g p.1 (t p.2)) + e.W n p * Real.exp (-1 * φ.g p.1 (t p.2)) := by
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ (e.W_nonneg p)
    have a := Real.add_one_le_exp (φ.g p.1 (t p.2))
    have b := Real.add_one_le_exp (-φ.g p.1 (t p.2))
    have a' := Real.exp_pos (φ.g p.1 (t p.2))
    have b' := Real.exp_pos (-φ.g p.1 (t p.2))
    rw [one_mul, neg_one_mul]
    rcases abs_cases (φ.g p.1 (t p.2)) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have i3 : Integrable (fun p => e.W n p * |φ.g p.1 (t p.2)|) (ref φ G n) := by
    refine (i1.add i2).mono' (e.W_meas.mul gm.abs).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (e.W_nonneg p) (abs_nonneg _))]
    exact low p
  refine ⟨i3, (integral_mono i3 (i1.add i2) low).trans ?_⟩
  have s := integral_add i1 i2
  simp only [Pi.add_apply] at s ⊢
  rw [s]
  simp only [abs_neg, abs_one, mul_one] at h1 h2
  linarith
end Energy

namespace Blend
variable {κ : Type} [Fintype κ] (B : Blend φ G κ) {n : ℕ}

/-- The derivative of the exponent of one replica in the direction of one input. -/
def lead (θ : ℝ) (ω : Ω) (σ : S) (α : κ) (σ' : S) : ℝ := ∑ β, B.jump σ σ' α β * B.f1 β ω σ' (B.X θ ω σ')

omit [SigmaFinite G] [NeZero G] in
theorem pair_lead (θ : ℝ) (ω : Ω) (σ σ' : S) : B.pair θ ω σ σ' = ∑ α, B.f1 α ω σ (B.X θ ω σ) * B.lead θ ω σ α σ' := by
  simp only [pair, lead, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

omit [SigmaFinite G] [NeZero G] in
theorem lead_meas (θ : ℝ) (ω : Ω) (σ : S) (α : κ) : Measurable (B.lead θ ω σ α) :=
  Finset.measurable_fun_sum _ fun β _ => ((B.jump_meas α β).comp (measurable_const.prodMk measurable_id)).mul
    ((B.at_meas θ (B.f1_meas β)).comp (measurable_const.prodMk measurable_id))

omit [SigmaFinite G] [NeZero G] in
theorem lead_le (θ : ℝ) (ω : Ω) (σ : S) (α : κ) (σ' : S) : |B.lead θ ω σ α σ'| ≤ Fintype.card κ * (2 * B.v * B.L) := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun β _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
  rw [abs_mul]
  have h := B.jump_le σ σ' α β
  exact mul_le_mul h (B.f1_le _ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans h)

omit [SigmaFinite G] [NeZero G] in
theorem next_lead (θ : ℝ) (ω : Ω) (σ : S) : B.next θ ω σ = ∑ α, B.f1 α ω σ (B.X θ ω σ) * ∫ σ', B.lead θ ω σ α σ' ∂(B.at' θ).gibbs ω := by
  simp only [next, B.pair_lead]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun α _ => integral_const_mul _ _
  · exact fun α _ => (B.gibbs_bdd θ ω (B.lead_meas θ ω σ α) (B.lead_le θ ω σ α)).const_mul _

omit [NeZero G] in
theorem next_meas (θ : ℝ) : Measurable fun q : Ω × S => B.next θ q.1 q.2 := by
  have h : (fun q : Ω × S => B.next θ q.1 q.2) = fun q => (∫ σ', Real.exp ((B.at' θ).E q.1 σ') * B.pair θ q.1 q.2 σ' ∂G) / (B.at' θ).Z q.1 := funext fun q => (B.at' θ).ave _ _
  rw [h]
  have h1 : Measurable fun p : (Ω × S) × S => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have h2 : Measurable fun p : (Ω × S) × S => (p.1.1, (p.1.2, p.2)) := measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)
  have m1 := (B.at' θ).meas.comp h1
  have m2 := (B.pair_meas θ).comp h2
  simp only [Function.comp_def, Function.uncurry] at m1 m2
  have m : Measurable fun p : (Ω × S) × S => Real.exp ((B.at' θ).E p.1.1 p.2) * B.pair θ p.1.1 p.1.2 p.2 := m1.exp.mul m2
  exact (m.stronglyMeasurable.integral_prod_right (ν := G)).measurable.div ((B.at' θ).Z_meas.comp measurable_fst)

omit [SigmaFinite G] [NeZero G] in
theorem next_le (θ : ℝ) (ω : Ω) (σ : S) : |B.next θ ω σ| ≤ B.cap := by
  have c0 : 0 ≤ B.cap := (abs_nonneg _).trans (B.pair_le θ ω σ σ)
  have h : ‖∫ σ', B.pair θ ω σ σ' ∂(B.at' θ).gibbs ω‖ ≤ B.cap * _ := norm_integral_le_of_norm_le_const (Eventually.of_forall fun σ' => B.pair_le θ ω σ σ')
  exact h.trans (mul_le_of_le_one_right c0 measureReal_le_one)

/-- Integration by parts along one direction. -/
theorem part_one [Nonempty S] (θ : ℝ) (l : Fin n) {Ψ : (Fin n → S) → ℝ} (Ψm : Measurable Ψ) {C : ℝ} (hC : ∀ s, |Ψ s| ≤ C) (α : κ) {c : S → T} (hc : Measurable c) :
    Integrable (fun p => (B.at' θ).W n p * (Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * φ.g p.1 (c (p.2 l)))) (Energy.ref φ G n) ∧
      Integrable (fun p => (B.at' θ).W n p * (Ψ p.2 * ∑ β, B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * B.dir θ (c (p.2 l)) (p.2 l) β +
          Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * (∑ l', (B.at' θ).D' p.1 (c (p.2 l)) (p.2 l') - n * (B.at' θ).J (p.1, c (p.2 l))))) (Energy.ref φ G n) ∧
      ∫ p, (B.at' θ).W n p * (Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * φ.g p.1 (c (p.2 l))) ∂Energy.ref φ G n =
        ∫ p, (B.at' θ).W n p * (Ψ p.2 * ∑ β, B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * B.dir θ (c (p.2 l)) (p.2 l) β +
          Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * (∑ l', (B.at' θ).D' p.1 (c (p.2 l)) (p.2 l') - n * (B.at' θ).J (p.1, c (p.2 l)))) ∂Energy.ref φ G n := by
  obtain ⟨σ₀⟩ := ‹Nonempty S›
  have : Nonempty T := ⟨c σ₀⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC fun _ => σ₀)
  have ht : Measurable fun s : Fin n → S => c (s l) := hc.comp (measurable_pi_apply l)
  have pl : Measurable fun p : Ω × (Fin n → S) => (p.1, p.2 l) := measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)
  have act (ε : ℝ) (p : Ω × (Fin n → S)) : Ψ (φ.act (fun s => c (s l)) ε p).2 * B.f1 α (φ.act (fun s => c (s l)) ε p).1 ((φ.act (fun s => c (s l)) ε p).2 l) (B.X θ (φ.act (fun s => c (s l)) ε p).1 ((φ.act (fun s => c (s l)) ε p).2 l)) =
      Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l) + ε • B.dir θ (c (p.2 l)) (p.2 l)) := by
    simp only [Field.act, B.f1_calm, B.X_move]
  refine (B.at' θ).replica_parts B.size_le ht (F := fun p => Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)))
    (F' := fun p => Ψ p.2 * ∑ β, B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * B.dir θ (c (p.2 l)) (p.2 l) β) (B := C * B.L) (L := C * (B.L * (Fintype.card κ * (2 * B.v))))
    ((Ψm.comp measurable_snd).mul ((B.at_meas θ (B.f1_meas α)).comp pl)) ?_ (fun p => ?_) (fun p ε ε' _ _ => ?_) fun p => ?_
  · refine (Ψm.comp measurable_snd).mul (Finset.measurable_fun_sum _ fun β _ => ((B.at_meas θ (B.f2_meas α β)).comp pl).mul ?_)
    exact (measurable_pi_apply β).comp ((B.dir_meas θ).comp ((hc.comp ((measurable_pi_apply l).comp measurable_snd)).prodMk ((measurable_pi_apply l).comp measurable_snd)))
  · rw [abs_mul]
    exact mul_le_mul (hC _) (B.f1_le _ _ _ _) (abs_nonneg _) C0
  · rw [act, act, ← mul_sub, abs_mul, mul_assoc C]
    exact mul_le_mul (hC _) (B.line_lip θ p.1 (c (p.2 l)) (p.2 l) (B.der2 α p.1 (p.2 l)) (fun β x => B.f2_le α β p.1 (p.2 l) x) ε ε') (abs_nonneg _) C0
  · simp only [act]
    exact (B.line_deriv θ p.1 (c (p.2 l)) (p.2 l) (B.der2 α p.1 (p.2 l))).const_mul _

/-- **The mean slope of one replica.** -/
theorem parts [Nonempty S] (θ : ℝ) (l : Fin n) {Ψ : (Fin n → S) → ℝ} (Ψm : Measurable Ψ) {C : ℝ} (hC : ∀ s, |Ψ s| ≤ C) :
    Integrable (fun p => (B.at' θ).W n p * (Ψ p.2 * B.slope θ p.1 (p.2 l))) (Energy.ref φ G n) ∧
      ∫ p, (B.at' θ).W n p * (Ψ p.2 * B.slope θ p.1 (p.2 l)) ∂Energy.ref φ G n =
        Real.sin θ * Real.cos θ * ∫ p, (B.at' θ).W n p * (Ψ p.2 * (B.self θ p.1 (p.2 l) + ∑ l', B.pair θ p.1 (p.2 l) (p.2 l') - n * B.next θ p.1 (p.2 l))) ∂Energy.ref φ G n := by
  have pa (α : κ) := B.part_one θ l Ψm hC α (B.a_meas α)
  have pb (α : κ) := B.part_one θ l Ψm hC α (B.b_meas α)
  have mi : Integrable (fun p : Ω × (Fin n → S) => (B.at' θ).W n p * (Ψ p.2 * (2 * Real.sin θ * Real.cos θ * B.m (p.2 l)))) (Energy.ref φ G n) := by
    obtain ⟨σ₀⟩ := ‹Nonempty S›
    refine (B.at' θ).int_bdd ((Ψm.comp measurable_snd).mul ((B.m_meas.comp ((measurable_pi_apply l).comp measurable_snd)).const_mul _)) (B := C * (|2 * Real.sin θ * Real.cos θ| * B.L)) fun p => ?_
    rw [abs_mul, abs_mul]
    exact mul_le_mul (hC _) (mul_le_mul_of_nonneg_left (B.m_le _) (abs_nonneg _)) (mul_nonneg (abs_nonneg _) (abs_nonneg _)) ((abs_nonneg _).trans (hC fun _ => σ₀))
  set ua : κ → Ω × (Fin n → S) → ℝ := fun α p => (B.at' θ).W n p * (Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * φ.g p.1 (B.a α (p.2 l))) with hua
  set ub : κ → Ω × (Fin n → S) → ℝ := fun α p => (B.at' θ).W n p * (Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * φ.g p.1 (B.b α (p.2 l))) with hub
  set va : κ → Ω × (Fin n → S) → ℝ := fun α p => (B.at' θ).W n p * (Ψ p.2 * ∑ β, B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * B.dir θ (B.a α (p.2 l)) (p.2 l) β +
          Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * (∑ l', (B.at' θ).D' p.1 (B.a α (p.2 l)) (p.2 l') - n * (B.at' θ).J (p.1, B.a α (p.2 l)))) with hva
  set vb : κ → Ω × (Fin n → S) → ℝ := fun α p => (B.at' θ).W n p * (Ψ p.2 * ∑ β, B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * B.dir θ (B.b α (p.2 l)) (p.2 l) β +
          Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * (∑ l', (B.at' θ).D' p.1 (B.b α (p.2 l)) (p.2 l') - n * (B.at' θ).J (p.1, B.b α (p.2 l)))) with hvb
  set w : Ω × (Fin n → S) → ℝ := fun p => (B.at' θ).W n p * (Ψ p.2 * (2 * Real.sin θ * Real.cos θ * B.m (p.2 l))) with hw
  have e1 : (fun p => (B.at' θ).W n p * (Ψ p.2 * B.slope θ p.1 (p.2 l))) = fun p => ∑ α, (Real.cos θ * ua α p - Real.sin θ * ub α p) + w p := by
    funext p
    simp only [hua, hub, hw, slope, mul_add, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun α _ => by ring
  have ja (α : κ) (ω : Ω) (σ σ' : S) : (B.at' θ).D' ω (B.a α σ) σ' = Real.sin θ * ∑ β, B.cov (B.a α σ) (B.a β σ') * B.f1 β ω σ' (B.X θ ω σ') := by
    change ∑ β, _ * B.dir θ _ _ β = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [dir, B.ab]; ring
  have jb (α : κ) (ω : Ω) (σ σ' : S) : (B.at' θ).D' ω (B.b α σ) σ' = Real.cos θ * ∑ β, B.cov (B.b α σ) (B.b β σ') * B.f1 β ω σ' (B.X θ ω σ') := by
    change ∑ β, _ * B.dir θ _ _ β = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [dir, B.ba]; ring
  have jl (α : κ) (ω : Ω) (σ σ' : S) : Real.cos θ * (B.at' θ).D' ω (B.a α σ) σ' - Real.sin θ * (B.at' θ).D' ω (B.b α σ) σ' = Real.sin θ * Real.cos θ * B.lead θ ω σ α σ' := by
    rw [ja, jb]
    have : B.lead θ ω σ α σ' = ∑ β, B.cov (B.a α σ) (B.a β σ') * B.f1 β ω σ' (B.X θ ω σ') - ∑ β, B.cov (B.b α σ) (B.b β σ') * B.f1 β ω σ' (B.X θ ω σ') := by
      rw [lead, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun β _ => by rw [jump]; ring
    rw [this]; ring
  have jj (α : κ) (ω : Ω) (σ : S) : Real.cos θ * (B.at' θ).J (ω, B.a α σ) - Real.sin θ * (B.at' θ).J (ω, B.b α σ) = Real.sin θ * Real.cos θ * ∫ σ', B.lead θ ω σ α σ' ∂(B.at' θ).gibbs ω := by
    have i (t : T) : Integrable ((B.at' θ).D' ω t) ((B.at' θ).gibbs ω) := B.gibbs_bdd θ ω ((B.at' θ).D'_at (ω, t)) ((B.at' θ).slope ω t)
    rw [← integral_const_mul, Energy.J, Energy.J, ← integral_const_mul, ← integral_const_mul, ← integral_sub ((i _).const_mul _) ((i _).const_mul _)]
    exact integral_congr_ae (Eventually.of_forall fun σ' => jl α ω σ σ')
  have e2 : (fun p => ∑ α, (Real.cos θ * va α p - Real.sin θ * vb α p) + w p) =
      fun p => Real.sin θ * Real.cos θ * ((B.at' θ).W n p * (Ψ p.2 * (B.self θ p.1 (p.2 l) + ∑ l', B.pair θ p.1 (p.2 l) (p.2 l') - n * B.next θ p.1 (p.2 l)))) := by
    funext p
    have k (α : κ) : Real.cos θ * va α p - Real.sin θ * vb α p = Real.sin θ * Real.cos θ * ((B.at' θ).W n p * (Ψ p.2 * (∑ β, B.jump (p.2 l) (p.2 l) α β * B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) +
        B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * (∑ l', B.lead θ p.1 (p.2 l) α (p.2 l') - n * ∫ σ', B.lead θ p.1 (p.2 l) α σ' ∂(B.at' θ).gibbs p.1)))) := by
      have k1 : Real.cos θ * ∑ β, B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * B.dir θ (B.a α (p.2 l)) (p.2 l) β - Real.sin θ * ∑ β, B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * B.dir θ (B.b α (p.2 l)) (p.2 l) β =
          Real.sin θ * Real.cos θ * ∑ β, B.jump (p.2 l) (p.2 l) α β * B.f2 α β p.1 (p.2 l) (B.X θ p.1 (p.2 l)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun β _ => by rw [dir, dir, B.ab, B.ba, jump]; ring
      have k2 : Real.cos θ * ∑ l', (B.at' θ).D' p.1 (B.a α (p.2 l)) (p.2 l') - Real.sin θ * ∑ l', (B.at' θ).D' p.1 (B.b α (p.2 l)) (p.2 l') = Real.sin θ * Real.cos θ * ∑ l', B.lead θ p.1 (p.2 l) α (p.2 l') := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun l' _ => jl α p.1 (p.2 l) (p.2 l')
      have k3 := jj α p.1 (p.2 l)
      simp only [hva, hvb]
      linear_combination ((B.at' θ).W n p * Ψ p.2) * k1 + ((B.at' θ).W n p * Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l))) * k2 -
        ((B.at' θ).W n p * Ψ p.2 * B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * n) * k3
    rw [Finset.sum_congr rfl fun α _ => k α, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib]
    have k4 : ∑ α, B.f1 α p.1 (p.2 l) (B.X θ p.1 (p.2 l)) * (∑ l', B.lead θ p.1 (p.2 l) α (p.2 l') - n * ∫ σ', B.lead θ p.1 (p.2 l) α σ' ∂(B.at' θ).gibbs p.1) =
        ∑ l', B.pair θ p.1 (p.2 l) (p.2 l') - n * B.next θ p.1 (p.2 l) := by
      simp only [mul_sub, Finset.sum_sub_distrib, B.next_lead, B.pair_lead]
      congr 1
      · simp only [Finset.mul_sum]; exact Finset.sum_comm
      · simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun α _ => by ring
    rw [k4]
    simp only [hw, self]
    ring
  have s1 : Integrable (fun p => ∑ α, (Real.cos θ * ua α p - Real.sin θ * ub α p) + w p) (Energy.ref φ G n) :=
    (integrable_finsetSum _ fun α _ => ((pa α).1.const_mul _).sub ((pb α).1.const_mul _)).add mi
  refine ⟨by rw [e1]; exact s1, ?_⟩
  have ua1 (α : κ) : Integrable (fun p => Real.cos θ * ua α p) (Energy.ref φ G n) := (pa α).1.const_mul _
  have ub1 (α : κ) : Integrable (fun p => Real.sin θ * ub α p) (Energy.ref φ G n) := (pb α).1.const_mul _
  have va1 (α : κ) : Integrable (fun p => Real.cos θ * va α p) (Energy.ref φ G n) := (pa α).2.1.const_mul _
  have vb1 (α : κ) : Integrable (fun p => Real.sin θ * vb α p) (Energy.ref φ G n) := (pb α).2.1.const_mul _
  have d1 (α : κ) : Integrable (fun p => Real.cos θ * ua α p - Real.sin θ * ub α p) (Energy.ref φ G n) := (ua1 α).sub (ub1 α)
  have d2 (α : κ) : Integrable (fun p => Real.cos θ * va α p - Real.sin θ * vb α p) (Energy.ref φ G n) := (va1 α).sub (vb1 α)
  have t1 : ∫ p, (∑ α, (Real.cos θ * ua α p - Real.sin θ * ub α p) + w p) ∂Energy.ref φ G n = ∑ α, ∫ p, (Real.cos θ * ua α p - Real.sin θ * ub α p) ∂Energy.ref φ G n + ∫ p, w p ∂Energy.ref φ G n := by
    rw [integral_add (integrable_finsetSum _ fun α _ => d1 α) mi, integral_finsetSum _ fun α _ => d1 α]
  have t2 : ∫ p, (∑ α, (Real.cos θ * va α p - Real.sin θ * vb α p) + w p) ∂Energy.ref φ G n = ∑ α, ∫ p, (Real.cos θ * va α p - Real.sin θ * vb α p) ∂Energy.ref φ G n + ∫ p, w p ∂Energy.ref φ G n := by
    rw [integral_add (integrable_finsetSum _ fun α _ => d2 α) mi, integral_finsetSum _ fun α _ => d2 α]
  rw [← integral_const_mul, ← e2, e1, t1, t2]
  congr 1
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [integral_sub (ua1 α) (ub1 α), integral_sub (va1 α) (vb1 α), integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  have z1 : ∫ p, ua α p ∂Energy.ref φ G n = ∫ p, va α p ∂Energy.ref φ G n := (pa α).2.2
  have z2 : ∫ p, ub α p ∂Energy.ref φ G n = ∫ p, vb α p ∂Energy.ref φ G n := (pb α).2.2
  rw [z1, z2]

/-- The bound for the mean absolute slope. -/
def wide (n : ℕ) : ℝ := B.L * (Fintype.card κ * (2 * (2 * Real.exp (B.v / 2 + 2 * n * (B.L * (Fintype.card κ * (2 * B.v))))))) + 2 * B.L

omit [SigmaFinite G] [NeZero G] in
theorem slope_le (θ : ℝ) (ω : Ω) (σ : S) : |B.slope θ ω σ| ≤ B.L * B.Y ω σ + 2 * B.L := by
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [Y, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => ?_)
    rw [abs_mul]
    refine mul_le_mul (B.f1_le _ _ _ _) ((abs_sub _ _).trans ?_) (abs_nonneg _) B.L0
    rw [abs_mul, abs_mul]
    exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one θ)) (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one θ))
  · have a : |Real.sin θ * Real.cos θ| ≤ 1 := by rw [abs_mul]; exact mul_le_one₀ (Real.abs_sin_le_one θ) (abs_nonneg _) (Real.abs_cos_le_one θ)
    have e : 2 * Real.sin θ * Real.cos θ * B.m σ = 2 * ((Real.sin θ * Real.cos θ) * B.m σ) := by ring
    rw [e, abs_mul, abs_mul, abs_two]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (abs_nonneg _) a).trans (B.m_le σ)) zero_le_two

/-- **The mean absolute slope is bounded**, uniformly in the angle. -/
theorem slope_abs [Nonempty S] (θ : ℝ) (l : Fin n) :
    Integrable (fun p => (B.at' θ).W n p * |B.slope θ p.1 (p.2 l)|) (Energy.ref φ G n) ∧
      ∫ p, (B.at' θ).W n p * |B.slope θ p.1 (p.2 l)| ∂Energy.ref φ G n ≤ B.wide n := by
  obtain ⟨σ₀⟩ := ‹Nonempty S›
  have pl : Measurable fun p : Ω × (Fin n → S) => (p.1, p.2 l) := measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd)
  have tm {c : S → T} (hc : Measurable c) : Measurable fun s : Fin n → S => c (s l) := hc.comp (measurable_pi_apply l)
  rcases isEmpty_or_nonempty T with hT | hT
  · have hκ : IsEmpty κ := ⟨fun α => hT.elim (B.a α σ₀)⟩
    have b (p : Ω × (Fin n → S)) : |B.slope θ p.1 (p.2 l)| ≤ 2 * B.L := by
      have := B.slope_le θ p.1 (p.2 l)
      simpa [Y] using this
    have m : Measurable fun p : Ω × (Fin n → S) => |B.slope θ p.1 (p.2 l)| := ((B.slope_meas θ).comp pl).abs
    have i := (B.at' θ).int_bdd m (B := 2 * B.L) fun p => by rw [abs_abs]; exact b p
    refine ⟨i, (integral_mono i ((B.at' θ).W_int.mul_const (2 * B.L)) fun p => mul_le_mul_of_nonneg_left (b p) ((B.at' θ).W_nonneg p)).trans ?_⟩
    rw [integral_mul_const, (B.at' θ).W_one, one_mul, wide]
    simp
  have qa (α : κ) := (B.at' θ).abs_moment (n := n) B.size_le (tm (B.a_meas α))
  have qb (α : κ) := (B.at' θ).abs_moment (n := n) B.size_le (tm (B.b_meas α))
  set K := 2 * Real.exp (B.v / 2 + 2 * n * (B.L * (Fintype.card κ * (2 * B.v)))) with hK
  set u : Ω × (Fin n → S) → ℝ := fun p => B.L * ∑ α, ((B.at' θ).W n p * |φ.g p.1 (B.a α (p.2 l))| + (B.at' θ).W n p * |φ.g p.1 (B.b α (p.2 l))|) + 2 * B.L * (B.at' θ).W n p with hu
  have i1 : Integrable (fun p : Ω × (Fin n → S) => ∑ α, ((B.at' θ).W n p * |φ.g p.1 (B.a α (p.2 l))| + (B.at' θ).W n p * |φ.g p.1 (B.b α (p.2 l))|)) (Energy.ref φ G n) :=
    integrable_finsetSum _ fun α _ => (qa α).1.add (qb α).1
  have ui : Integrable u (Energy.ref φ G n) := (i1.const_mul _).add ((B.at' θ).W_int.const_mul _)
  have le (p : Ω × (Fin n → S)) : (B.at' θ).W n p * |B.slope θ p.1 (p.2 l)| ≤ u p := by
    refine (mul_le_mul_of_nonneg_left (B.slope_le θ p.1 (p.2 l)) ((B.at' θ).W_nonneg p)).trans (le_of_eq ?_)
    simp only [hu, Y, ← mul_add, ← Finset.mul_sum]; ring
  have i : Integrable (fun p => (B.at' θ).W n p * |B.slope θ p.1 (p.2 l)|) (Energy.ref φ G n) := by
    refine ui.mono' ((B.at' θ).W_meas.mul ((B.slope_meas θ).comp pl).abs).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ((B.at' θ).W_nonneg p) (abs_nonneg _))]
    exact le p
  refine ⟨i, (integral_mono i ui le).trans ?_⟩
  have j1 (α : κ) : Integrable (fun p => (B.at' θ).W n p * |φ.g p.1 (B.a α (p.2 l))| + (B.at' θ).W n p * |φ.g p.1 (B.b α (p.2 l))|) (Energy.ref φ G n) := (qa α).1.add (qb α).1
  rw [hu, integral_add (i1.const_mul _) ((B.at' θ).W_int.const_mul _), integral_const_mul, integral_const_mul, (B.at' θ).W_one, mul_one, wide,
    integral_finsetSum _ fun α _ => j1 α]
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ B.L0) le_rfl
  have r (α : κ) : ∫ p, ((B.at' θ).W n p * |φ.g p.1 (B.a α (p.2 l))| + (B.at' θ).W n p * |φ.g p.1 (B.b α (p.2 l))|) ∂Energy.ref φ G n ≤ 2 * K := by
    rw [integral_add (qa α).1 (qb α).1, two_mul]
    exact add_le_add (qa α).2 (qb α).2
  refine (Finset.sum_le_sum fun α _ => r α).trans (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
end Blend
end Projection.Gibbs
#print axioms Projection.Gibbs.Energy.exp_moment
#print axioms Projection.Gibbs.Blend.parts
#print axioms Projection.Gibbs.Blend.slope_abs
