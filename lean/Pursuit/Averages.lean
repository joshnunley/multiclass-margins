import Pursuit.BlendRise
/-! **Averages over the disorder and the replicas.** Linear rules, averages that use only some of the
replicas, and the comparison of two energies whose difference is bounded. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S]

/-- Some of the independent draws. -/
theorem draw_sub {I J : Type} [Fintype I] [Fintype J] {μ : Measure S} [IsProbabilityMeasure μ] {e : I → J} (he : Function.Injective e) :
    MeasurePreserving (fun s : J → S => fun i => s (e i)) (Measure.pi fun _ => μ) (Measure.pi fun _ => μ) := by
  classical
  have mm : Measurable fun s : J → S => fun i => s (e i) := measurable_pi_lambda _ fun j => measurable_pi_apply (e j)
  refine ⟨mm, (Measure.pi_eq fun t ht => ?_).symm⟩
  rw [Measure.map_apply mm (MeasurableSet.univ_pi ht)]
  let t' : J → Set S := fun i => if h : ∃ j, e j = i then t h.choose else univ
  have a (j : I) : t' (e j) = t j := by
    have h : ∃ j', e j' = e j := ⟨j, rfl⟩
    simp only [t', dif_pos h]
    rw [he h.choose_spec]
  have p : (fun s : J → S => fun i => s (e i)) ⁻¹' (univ.pi t) = univ.pi t' := by
    ext s
    simp only [mem_preimage, mem_univ_pi]
    refine ⟨fun h i => ?_, fun h j => a j ▸ h (e j)⟩
    by_cases q : ∃ j, e j = i
    · obtain ⟨j, rfl⟩ := q
      rw [a]; exact h j
    · simp only [t', dif_neg q, mem_univ]
  rw [p, Measure.pi_pi]
  refine (Fintype.prod_of_injective e he (fun j => μ (t j)) (fun i => μ (t' i)) (fun i hi => ?_) fun j => by rw [a]).symm
  have : ¬ ∃ j, e j = i := fun ⟨j, h⟩ => hi ⟨j, h⟩
  simp only [t', dif_neg this, measure_univ]

variable {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G] {n : ℕ}
namespace Energy
variable (e : Energy φ G) {Φ Φ' : Ω → (Fin n → S) → ℝ} {C C' : ℝ}

theorem prob_ae : ∀ᵐ ω ∂φ.P, IsProbabilityMeasure (e.gibbs ω) := e.fin.mono fun _ h => Fine.prob e h

theorem av_congr (h : ∀ ω s, Φ ω s = Φ' ω s) : e.av n Φ = e.av n Φ' := by
  have : Φ = Φ' := funext fun ω => funext fun s => h ω s
  rw [this]

theorem av_int' (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) : Integrable (fun p : Ω × (Fin n → S) => e.W n p * Φ p.1 p.2) (ref φ G n) :=
  e.int_bdd (Φ := fun p => Φ p.1 p.2) m fun p => hC p.1 p.2

theorem av_rep (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) : e.av n Φ = ∫ p, e.W n p * Φ p.1 p.2 ∂ref φ G n :=
  (e.av_eq (e.av_int' m hC)).symm

theorem av_mono (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) (m' : Measurable (Function.uncurry Φ')) (hC' : ∀ ω s, |Φ' ω s| ≤ C')
    (h : ∀ ω s, Φ ω s ≤ Φ' ω s) : e.av n Φ ≤ e.av n Φ' := by
  rw [e.av_rep m hC, e.av_rep m' hC']
  exact integral_mono (e.av_int' m hC) (e.av_int' m' hC') fun p => mul_le_mul_of_nonneg_left (h _ _) (e.W_nonneg p)

theorem av_add (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) (m' : Measurable (Function.uncurry Φ')) (hC' : ∀ ω s, |Φ' ω s| ≤ C') :
    e.av n (fun ω s => Φ ω s + Φ' ω s) = e.av n Φ + e.av n Φ' := by
  have ms : Measurable (Function.uncurry fun ω s => Φ ω s + Φ' ω s) := m.add m'
  rw [e.av_rep m hC, e.av_rep m' hC', e.av_rep ms (C := C + C') fun ω s => (abs_add_le _ _).trans (add_le_add (hC _ _) (hC' _ _)),
    ← integral_add (e.av_int' m hC) (e.av_int' m' hC')]
  exact integral_congr_ae (Eventually.of_forall fun p => mul_add _ _ _)

theorem av_mul (c : ℝ) : e.av n (fun ω s => c * Φ ω s) = c * e.av n Φ := by simp only [av, integral_const_mul]

theorem av_neg : e.av n (fun ω s => -Φ ω s) = -e.av n Φ := by simp only [av, integral_neg]

theorem av_sub (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) (m' : Measurable (Function.uncurry Φ')) (hC' : ∀ ω s, |Φ' ω s| ≤ C') :
    e.av n (fun ω s => Φ ω s - Φ' ω s) = e.av n Φ - e.av n Φ' := by
  have a := e.av_add m hC (Φ' := fun ω s => -Φ' ω s) (C' := C') m'.neg fun ω s => by rw [abs_neg]; exact hC' ω s
  rw [e.av_neg] at a
  simpa only [sub_eq_add_neg] using a

theorem av_sum {ι : Type} (t : Finset ι) {F : ι → Ω → (Fin n → S) → ℝ} {c : ι → ℝ} (m : ∀ i, Measurable (Function.uncurry (F i))) (hC : ∀ i ω s, |F i ω s| ≤ c i) :
    e.av n (fun ω s => ∑ i ∈ t, F i ω s) = ∑ i ∈ t, e.av n (F i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [av]
  | insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    have ms : Measurable (Function.uncurry fun ω s => ∑ i ∈ t, F i ω s) := Finset.measurable_fun_sum _ fun j _ => m j
    rw [e.av_add (C' := ∑ i ∈ t, c i) (m i) (hC i) ms fun ω s => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hC j ω s), ih]

theorem av_const (c : ℝ) : e.av n (fun _ _ => c) = c := by
  have h : ∀ᵐ ω ∂φ.P, ∫ _ : Fin n → S, c ∂(Measure.pi fun _ : Fin n => e.gibbs ω) = c := e.prob_ae.mono fun ω h => by simp
  rw [av, integral_congr_ae h]; simp

theorem av_abs (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) : |e.av n Φ| ≤ e.av n fun ω s => |Φ ω s| := by
  have mb : Measurable (Function.uncurry fun ω s => |Φ ω s|) := m.abs
  have hb (ω s) : |(|Φ ω s|)| ≤ C := by rw [abs_abs]; exact hC ω s
  refine abs_le.mpr ⟨?_, e.av_mono m hC mb hb fun ω s => le_abs_self _⟩
  rw [← e.av_neg]
  exact e.av_mono (C := C) (Φ := fun ω s => -|Φ ω s|) mb.neg (fun ω s => by rw [abs_neg]; exact hb ω s) m hC fun ω s => neg_abs_le _

theorem av_nonneg (h : ∀ ω s, 0 ≤ Φ ω s) : 0 ≤ e.av n Φ := integral_nonneg fun ω => integral_nonneg fun s => h ω s

theorem av_le (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) : |e.av n Φ| ≤ C := by
  refine (e.av_abs m hC).trans ?_
  have mb : Measurable (Function.uncurry fun ω s => |Φ ω s|) := m.abs
  refine (e.av_mono (C := C) (C' := |C|) mb (fun ω s => by rw [abs_abs]; exact hC ω s) (Φ' := fun _ _ => C) measurable_const (fun _ _ => le_rfl) hC).trans ?_
  rw [e.av_const]

/-- Averages that use only some of the replicas. -/
theorem av_some {m : ℕ} {i : Fin m → Fin n} (hi : Function.Injective i) {F : Ω → (Fin m → S) → ℝ} (mF : Measurable (Function.uncurry F)) :
    e.av n (fun ω s => F ω fun j => s (i j)) = e.av m F := by
  refine integral_congr_ae (e.prob_ae.mono fun ω h => ?_)
  have p := draw_sub (μ := e.gibbs ω) hi
  have mo : Measurable (F ω) := mF.comp measurable_prodMk_left
  have q := integral_map (μ := Measure.pi fun _ : Fin n => e.gibbs ω) (φ := fun s : Fin n → S => fun j => s (i j)) p.measurable.aemeasurable (f := F ω) mo.aestronglyMeasurable
  rw [p.map_eq] at q
  exact q.symm

/-- An average over one more replica. -/
theorem av_next (l : Fin n) {g : Ω → S → S → ℝ} (mg : Measurable fun q : Ω × (S × S) => g q.1 q.2.1 q.2.2) {c : ℝ} (hg : ∀ ω σ σ', |g ω σ σ'| ≤ c) :
    e.av n (fun ω s => ∫ σ', g ω (s l) σ' ∂e.gibbs ω) = e.av 2 fun ω s => g ω (s 0) (s 1) := by
  refine integral_congr_ae (e.prob_ae.mono fun ω h => ?_)
  have mo : Measurable fun q : S × S => g ω q.1 q.2 := mg.comp measurable_prodMk_left
  have io : Integrable (fun q : S × S => g ω q.1 q.2) ((e.gibbs ω).prod (e.gibbs ω)) := Integrable.of_bound mo.aestronglyMeasurable c (Eventually.of_forall fun q => hg _ _ _)
  have a : ∫ s : Fin n → S, ∫ σ', g ω (s l) σ' ∂e.gibbs ω ∂(Measure.pi fun _ => e.gibbs ω) = ∫ σ, ∫ σ', g ω σ σ' ∂e.gibbs ω ∂e.gibbs ω := by
    have p := measurePreserving_eval (fun _ : Fin n => e.gibbs ω) l
    have q := integral_map (μ := Measure.pi fun _ : Fin n => e.gibbs ω) (φ := Function.eval l) p.measurable.aemeasurable (f := fun σ => ∫ σ', g ω σ σ' ∂e.gibbs ω)
      (mo.stronglyMeasurable.integral_prod_right (ν := e.gibbs ω)).aestronglyMeasurable
    rw [p.map_eq] at q
    exact q.symm
  have b := (measurePreserving_finTwoArrow (e.gibbs ω)).integral_comp (MeasurableEquiv.measurableEmbedding _) fun q : S × S => g ω q.1 q.2
  rw [integral_prod _ io] at b
  simp only
  rw [a, ← b]
  rfl

/-- The average over one more state is measurable. -/
theorem over_meas {g : (Ω × S) × S → ℝ} (mg : Measurable g) : Measurable fun q : Ω × S => ∫ σ', g (q, σ') ∂e.gibbs q.1 := by
  have h : (fun q : Ω × S => ∫ σ', g (q, σ') ∂e.gibbs q.1) = fun q => (∫ σ', Real.exp (e.E q.1 σ') * g (q, σ') ∂G) / e.Z q.1 := funext fun q => e.ave _ _
  rw [h]
  have h1 : Measurable fun p : (Ω × S) × S => (p.1.1, p.2) := measurable_fst.fst.prodMk measurable_snd
  have m1 := e.meas.comp h1
  simp only [Function.comp_def, Function.uncurry] at m1
  have m : Measurable (Function.uncurry fun (q : Ω × S) σ' => Real.exp (e.E q.1 σ') * g (q, σ')) := m1.exp.mul mg
  exact (m.stronglyMeasurable.integral_prod_right (ν := G)).measurable.div (e.Z_meas.comp measurable_fst)

instance gibbs_zp (ω : Ω) : IsZeroOrProbabilityMeasure (e.gibbs ω) := by unfold gibbs; infer_instance

theorem over_le {g : S → ℝ} {c : ℝ} (hc : 0 ≤ c) (hg : ∀ σ, |g σ| ≤ c) (ω : Ω) : |∫ σ', g σ' ∂e.gibbs ω| ≤ c := by
  have h : ‖∫ σ', g σ' ∂e.gibbs ω‖ ≤ c * (e.gibbs ω).real univ := norm_integral_le_of_norm_le_const (Eventually.of_forall hg)
  exact h.trans (mul_le_of_le_one_right hc measureReal_le_one)

/-- **Two energies with a bounded difference** have comparable densities. -/
theorem W_compare (e e' : Energy φ G) {B : ℝ} {ω : Ω} (h : ∀ σ, |e.E ω σ - e'.E ω σ| ≤ B) (hω : e.Fine ω) (hω' : e'.Fine ω) (s : Fin n → S) :
    e.W n (ω, s) ≤ Real.exp (2 * n * B) * e'.W n (ω, s) := by
  have z' := Fine.Z_pos e' hω'
  have z := Fine.Z_pos e hω
  have a : ∏ l, Real.exp (e.E ω (s l)) ≤ Real.exp (n * B) * ∏ l, Real.exp (e'.E ω (s l)) := by
    rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have : ∑ l, e.E ω (s l) ≤ ∑ l : Fin n, (B + e'.E ω (s l)) := Finset.sum_le_sum fun l _ => by linarith [(abs_le.mp (h (s l))).2]
    rwa [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  have b : Real.exp (-B) * e'.Z ω ≤ e.Z ω := by
    rw [Z, Z, ← integral_const_mul]
    refine integral_mono (Integrable.const_mul hω' _) hω fun σ => ?_
    simp only
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (h σ)).1])
  have c := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le z'.le) b n
  have p0 : 0 ≤ ∏ l, Real.exp (e'.E ω (s l)) := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  simp only [W]
  rw [div_le_iff₀ (pow_pos z n)]
  refine a.trans ?_
  have d : Real.exp (2 * n * B) * ((∏ l, Real.exp (e'.E ω (s l))) / e'.Z ω ^ n) * (Real.exp (-B) * e'.Z ω) ^ n = Real.exp (n * B) * ∏ l, Real.exp (e'.E ω (s l)) := by
    rw [mul_pow, ← Real.exp_nat_mul, show (2 * n * B : ℝ) = n * B + n * B by ring, Real.exp_add, show (n * -B : ℝ) = -(n * B) by ring, Real.exp_neg]
    have := (Real.exp_pos (n * B)).ne'
    have := (pow_pos z' n).ne'
    field_simp
  rw [← d]
  exact mul_le_mul_of_nonneg_left c (mul_nonneg (Real.exp_pos _).le (div_nonneg p0 (pow_pos z' n).le))

/-- Averages of nonnegative functions for two energies with a bounded difference. -/
theorem av_compare (e e' : Energy φ G) {B : ℝ} (h : ∀ ω σ, |e.E ω σ - e'.E ω σ| ≤ B) (m : Measurable (Function.uncurry Φ)) (hC : ∀ ω s, |Φ ω s| ≤ C) (h0 : ∀ ω s, 0 ≤ Φ ω s) :
    e.av n Φ ≤ Real.exp (2 * n * B) * e'.av n Φ := by
  rw [e.av_rep m hC, e'.av_rep m hC, ← integral_const_mul]
  refine integral_mono_ae (e.av_int' m hC) ((e'.av_int' m hC).const_mul _) ?_
  have f1 : ∀ᵐ p ∂ref φ G n, e.Fine p.1 := e.fine_ref
  have f2 : ∀ᵐ p ∂ref φ G n, e'.Fine p.1 := e'.fine_ref
  filter_upwards [f1, f2] with p h1 h2
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (W_compare e e' (h p.1) h1 h2 p.2) (h0 _ _)
end Energy
end Projection.Gibbs
#print axioms Projection.Gibbs.draw_sub
#print axioms Projection.Gibbs.Energy.av_some
#print axioms Projection.Gibbs.Energy.av_next
#print axioms Projection.Gibbs.Energy.av_compare
