import Pursuit.Energy
/-! Integration by parts for a function of several replicas. All replicas share the disorder and
one normalizer. -/
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]
  {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G] (e : Energy φ G) {n : ℕ}

namespace Energy

/-- The joint density of `n` replicas. -/
def W (n : ℕ) (p : Ω × (Fin n → S)) : ℝ := (∏ l, Real.exp (e.E p.1 (p.2 l))) / e.Z p.1 ^ n

/-- The reference measure for the disorder and `n` replicas. -/
def ref (φ : Field Ω T) (G : Measure S) (n : ℕ) : Measure (Ω × (Fin n → S)) := φ.P.prod (Measure.pi fun _ => G)

omit [NeZero G] in
theorem W_meas : Measurable (e.W n) := by
  refine Measurable.div ?_ ((e.Z_meas.comp measurable_fst).pow_const n)
  exact Finset.measurable_fun_prod _ fun l _ => (e.meas.comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))).exp

omit [SigmaFinite G] [NeZero G] in
theorem W_nonneg (p : Ω × (Fin n → S)) : 0 ≤ e.W n p :=
  div_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (pow_nonneg (integral_nonneg fun _ => (Real.exp_pos _).le) n)

/-- For fixed disorder the density belongs to independent draws from the Gibbs measure. -/
theorem Fine.pi {ω : Ω} (h : e.Fine ω) : (Measure.pi fun _ : Fin n => G).withDensity (fun s => ENNReal.ofReal (e.W n (ω, s))) =
    Measure.pi fun _ : Fin n => e.gibbs ω := by
  have := h.prob
  have hZ := h.Z_pos
  refine (Measure.pi_eq fun s hs => ?_).symm
  have d (σ : Fin n → S) : e.W n (ω, σ) = ∏ l, Real.exp (e.E ω (σ l)) / e.Z ω := by
    rw [Finset.prod_div_distrib]; simp [W]
  have i (l : Fin n) : Integrable (fun x => Real.exp (e.E ω x) / e.Z ω) (G.restrict (s l)) := (Integrable.div_const h _).restrict
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), Measure.restrict_pi_pi]
  simp_rw [d]
  rw [← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod i)
    (Eventually.of_forall fun σ => Finset.prod_nonneg fun l _ => div_nonneg (Real.exp_pos _).le hZ.le),
    integral_fintype_prod_eq_prod (f := fun (_ : Fin n) (x : S) => Real.exp (e.E ω x) / e.Z ω), ENNReal.ofReal_prod_of_nonneg fun l _ => integral_nonneg fun _ => div_nonneg (Real.exp_pos _).le hZ.le]
  exact Finset.prod_congr rfl fun l _ => (tilted_apply_eq_ofReal_integral' _ (hs l)).symm

theorem Fine.pi_integral {ω : Ω} (h : e.Fine ω) (f : (Fin n → S) → ℝ) :
    ∫ s, e.W n (ω, s) * f s ∂(Measure.pi fun _ : Fin n => G) = ∫ s, f s ∂(Measure.pi fun _ : Fin n => e.gibbs ω) := by
  have m : Measurable fun s : Fin n → S => ENNReal.ofReal (e.W n (ω, s)) := (e.W_meas.comp measurable_prodMk_left).ennreal_ofReal
  rw [← h.pi e, integral_withDensity_eq_integral_toReal_smul m
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (e.W_nonneg _)]

omit [SigmaFinite G] [NeZero G] in
theorem fine_ref : ∀ᵐ p ∂ref φ G n, e.Fine p.1 := Measure.quasiMeasurePreserving_fst.ae e.fin

theorem W_int : Integrable (e.W n) (ref φ G n) := by
  refine ⟨e.W_meas.aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall e.W_nonneg), ref, lintegral_prod _ e.W_meas.ennreal_ofReal.aemeasurable]
  have h1 : ∀ᵐ ω ∂φ.P, ∫⁻ s, ENNReal.ofReal (e.W n (ω, s)) ∂(Measure.pi fun _ : Fin n => G) = 1 := by
    filter_upwards [e.fin] with ω h
    have := Fine.prob e h
    rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, Fine.pi e h]
    exact measure_univ
  rw [lintegral_congr_ae h1]
  simp

/-- The factor by which the density changes. -/
def R (t : (Fin n → S) → T) (ε : ℝ) (p : Ω × (Fin n → S)) : ℝ :=
  Real.exp (∑ l, e.D ε p.1 (t p.2) (p.2 l) - n * Real.log (e.I ε (p.1, t p.2)))

variable {t : (Fin n → S) → T}

omit [NeZero G] in
theorem R_meas (ht : Measurable t) (ε : ℝ) : Measurable (e.R t ε) := by
  have m : Measurable fun p : Ω × (Fin n → S) => (p.1, t p.2) := measurable_fst.prodMk (ht.comp measurable_snd)
  refine (Measurable.sub ?_ (((e.I_meas ε).comp m).log.const_mul _)).exp
  exact Finset.measurable_fun_sum _ fun l _ => (e.D_meas ε).comp (m.prodMk ((measurable_pi_apply l).comp measurable_snd))

omit [SigmaFinite G] in
/-- The normalizer after a shift. -/
theorem Fine.Z_move {ω : Ω} (h : e.Fine ω) (u : T) (ε : ℝ) : e.Z (φ.move ε u ω) = e.Z ω * e.I ε (ω, u) := by
  have h1 := h.Z_pos
  rw [I, e.ave, mul_div_cancel₀ _ h1.ne', Z]
  exact integral_congr_ae (Eventually.of_forall fun σ => by simp only [e.step, Real.exp_add])

omit [SigmaFinite G] in
theorem Fine.W_act {p : Ω × (Fin n → S)} (h : e.Fine p.1) {ε : ℝ} (hε : |ε| ≤ 2) : e.W n (φ.act t ε p) = e.W n p * e.R t ε p := by
  have h1 := h.I_pos e (t p.2) hε
  simp only [W, Field.act, R]
  rw [Fine.Z_move e h, mul_pow, Real.exp_sub, Real.exp_sum, mul_comm (n:ℝ), Real.exp_mul, Real.exp_log h1, Real.rpow_natCast, div_mul_div_comm]
  congr 1
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun l _ => by rw [e.step, Real.exp_add]

omit [SigmaFinite G] in
/-- The exponent of the factor is Lipschitz. -/
theorem Fine.Y_lip {p : Ω × (Fin n → S)} (h : e.Fine p.1) {ε ε' : ℝ} (hε : |ε| ≤ 2) (hε' : |ε'| ≤ 2) :
    |(∑ l, e.D ε p.1 (t p.2) (p.2 l) - n * Real.log (e.I ε (p.1, t p.2))) -
      (∑ l, e.D ε' p.1 (t p.2) (p.2 l) - n * Real.log (e.I ε' (p.1, t p.2)))| ≤ 2 * n * e.rate * |ε - ε'| := by
  have h1 : |∑ l, e.D ε p.1 (t p.2) (p.2 l) - ∑ l, e.D ε' p.1 (t p.2) (p.2 l)| ≤ n * (e.rate * |ε - ε'|) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ => e.lip p.1 (t p.2) (p.2 l) ε ε' hε hε').trans (le_of_eq ?_))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h2 := mul_le_mul_of_nonneg_left (h.I_lip e (t p.2) hε hε') (Nat.cast_nonneg (α := ℝ) n)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← abs_mul, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), mul_sub] at h2
  rw [abs_le] at h1 h2 ⊢
  constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

omit [SigmaFinite G] in
theorem Fine.Y_zero {p : Ω × (Fin n → S)} (h : e.Fine p.1) :
    ∑ l, e.D 0 p.1 (t p.2) (p.2 l) - n * Real.log (e.I 0 (p.1, t p.2)) = 0 := by
  simp [e.zero, h.I_zero e (t p.2)]

/-- **Integration by parts for replicas.** The field in the direction `t`, averaged against a
function `F` of the replicas and of the disorder, gives the derivative of `F`, plus the sum of
the derivatives of the energies of the replicas, minus `n` times their Gibbs average. -/
theorem replica_parts [Nonempty S] [Nonempty T] {cap : ℝ} (hc : ∀ u, φ.size u ≤ cap) (ht : Measurable t) {F F' : Ω × (Fin n → S) → ℝ} {B L : ℝ} (Fm : Measurable F) (F'm : Measurable F')
    (FB : ∀ p, |F p| ≤ B) (FL : ∀ p ε ε', |ε| ≤ 1 → |ε'| ≤ 1 → |F (φ.act t ε p) - F (φ.act t ε' p)| ≤ L * |ε - ε'|)
    (Fd : ∀ p, HasDerivAt (fun ε => F (φ.act t ε p)) (F' p) 0) :
    Integrable (fun p => e.W n p * (F p * φ.g p.1 (t p.2))) (ref φ G n) ∧
      Integrable (fun p => e.W n p * (F' p + F p * (∑ l, e.D' p.1 (t p.2) (p.2 l) - n * e.J (p.1, t p.2)))) (ref φ G n) ∧
      ∫ p, e.W n p * (F p * φ.g p.1 (t p.2)) ∂ref φ G n =
        ∫ p, e.W n p * (F' p + F p * (∑ l, e.D' p.1 (t p.2) (p.2 l) - n * e.J (p.1, t p.2))) ∂ref φ G n := by
  have hP : (φ.P : Measure Ω) ≠ 0 := IsProbabilityMeasure.ne_zero φ.P
  have nΩ : Nonempty Ω := by
    by_contra hn; rw [not_nonempty_iff] at hn; exact hP (Measure.eq_zero_of_isEmpty _)
  have hr := e.rate_nonneg
  have B0 : 0 ≤ B := (abs_nonneg _).trans (FB (Classical.arbitrary Ω, fun _ => Classical.arbitrary S))
  have L0 : 0 ≤ L := by
    have := (abs_nonneg _).trans (FL (Classical.arbitrary Ω, fun _ => Classical.arbitrary S) 1 0 (by norm_num) (by norm_num))
    simpa using this
  set C := Real.exp (2 * n * e.rate * 2) * (L + B * (2 * n * e.rate)) + Real.exp (2 * n * e.rate * 2) with hC
  have m : Measurable fun p : Ω × (Fin n → S) => (p.1, t p.2) := measurable_fst.prodMk (ht.comp measurable_snd)
  have Rle {p : Ω × (Fin n → S)} (h : e.Fine p.1) {ε : ℝ} (hε : |ε| ≤ 2) : e.R t ε p ≤ Real.exp (2 * n * e.rate * 2) := by
    refine Real.exp_le_exp.mpr ?_
    have := Fine.Y_lip e (t := t) h hε (ε' := 0) (by norm_num)
    rw [Fine.Y_zero e h, sub_zero, sub_zero] at this
    exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left hε (by positivity)))
  refine φ.parts (Measure.pi fun _ : Fin n => G) ht (W := e.W n) (F := F) (A := fun ε p => F (φ.act t ε p) * e.R t ε p) (B := B) (C := C)
    (A' := fun p => F' p + F p * (∑ l, e.D' p.1 (t p.2) (p.2 l) - n * e.J (p.1, t p.2)))
    (fun _ => hc _) e.W_nonneg e.W_meas e.W_int Fm FB (fun ε => (Fm.comp (φ.act_meas ht ε)).mul (e.R_meas ht ε)) ?_ ?_ ?_ ?_ ?_ ?_
  · refine F'm.add (Fm.mul (Measurable.sub ?_ ((e.J_meas.comp m).const_mul _)))
    exact Finset.measurable_fun_sum _ fun l _ => e.D'_meas.comp (m.prodMk ((measurable_pi_apply l).comp measurable_snd))
  · intro ε hε
    filter_upwards [e.fine_ref] with p h
    rw [Fine.W_act e h (hε.trans (by norm_num))]; ring
  · intro ε hε
    filter_upwards [e.fine_ref] with p h
    rw [Fine.W_act e h hε, mul_comm]
    refine mul_le_mul_of_nonneg_right ((Rle h hε).trans ?_) (e.W_nonneg p)
    rw [hC]; exact le_add_of_nonneg_left (by positivity)
  · filter_upwards [e.fine_ref] with p h ε ε' hε hε'
    have hε2 : |ε| ≤ 2 := hε.trans (by norm_num)
    have hε2' : |ε'| ≤ 2 := hε'.trans (by norm_num)
    have r1 : |e.R t ε p - e.R t ε' p| ≤ Real.exp (2 * n * e.rate * 2) * (2 * n * e.rate * |ε - ε'|) := by
      have c {a : ℝ} (ha : |a| ≤ 2) : ∑ l, e.D a p.1 (t p.2) (p.2 l) - n * Real.log (e.I a (p.1, t p.2)) ≤ 2 * n * e.rate * 2 := by
        have := Fine.Y_lip e (t := t) h ha (ε' := 0) (by norm_num)
        rw [Fine.Y_zero e h, sub_zero, sub_zero] at this
        exact (le_abs_self _).trans (this.trans (mul_le_mul_of_nonneg_left ha (by positivity)))
      exact (Fine.I_der.exp_sub_le (c hε2) (c hε2')).trans (mul_le_mul_of_nonneg_left (Fine.Y_lip e h hε2 hε2') (Real.exp_pos _).le)
    have r2 : |e.R t ε' p| ≤ Real.exp (2 * n * e.rate * 2) := by rw [abs_of_pos (show 0 < e.R t ε' p from Real.exp_pos _)]; exact Rle h hε2'
    have split : F (φ.act t ε p) * e.R t ε p - F (φ.act t ε' p) * e.R t ε' p =
        F (φ.act t ε p) * (e.R t ε p - e.R t ε' p) + (F (φ.act t ε p) - F (φ.act t ε' p)) * e.R t ε' p := by ring
    rw [split]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have a1 := mul_le_mul (FB (φ.act t ε p)) r1 (abs_nonneg _) B0
    have a2 := mul_le_mul (FL p ε ε' hε hε') r2 (abs_nonneg _) (by positivity)
    have a3 : 0 ≤ Real.exp (2 * n * e.rate * 2) * |ε - ε'| := by positivity
    calc _ ≤ _ := add_le_add a1 a2
      _ = Real.exp (2 * n * e.rate * 2) * (L + B * (2 * n * e.rate)) * |ε - ε'| := by ring
      _ ≤ C * |ε - ε'| := mul_le_mul_of_nonneg_right (by rw [hC]; exact le_add_of_nonneg_right (Real.exp_pos _).le) (abs_nonneg _)
  · filter_upwards [e.fine_ref] with p h
    have r0 : e.R t 0 p = 1 := by rw [R, Fine.Y_zero e h, Real.exp_zero]
    rw [r0, mul_one]; exact FB _
  · filter_upwards [e.fine_ref] with p h
    have r0 : e.R t 0 p = 1 := by rw [R, Fine.Y_zero e h, Real.exp_zero]
    have f0 : φ.act t 0 p = p := Prod.ext (φ.still _ _) rfl
    have d1 : HasDerivAt (fun ε => ∑ l, e.D ε p.1 (t p.2) (p.2 l)) (∑ l, e.D' p.1 (t p.2) (p.2 l)) 0 :=
      HasDerivAt.fun_sum fun l _ => e.der _ _ _
    have d2 := (Fine.I_der e h (t p.2)).log (by rw [h.I_zero e]; exact one_ne_zero)
    rw [h.I_zero e, div_one] at d2
    have d3 := (d1.sub (d2.const_mul (n:ℝ))).exp
    have y0 := Fine.Y_zero e (t := t) h
    simp only [Pi.sub_apply] at d3
    rw [y0, Real.exp_zero, one_mul] at d3
    have d4 := (Fd p).mul d3
    refine d4.congr_deriv ?_
    rw [y0, f0, Real.exp_zero]; ring
end Energy
end Projection.Gibbs
#print axioms Projection.Gibbs.Energy.Fine.pi
#print axioms Projection.Gibbs.Energy.replica_parts
