import Moment
import Order
import Rarity
/-! **The other direction of Theorem 2.** The second moment of the weights over a random sample is bounded, so with
probability bounded below some frame fits every row. By the pressure formula the unrestricted threshold is then at
most the number of dimensions per row. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal NNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- The facet normals of one label, numbered from zero. -/
def normals (l : Fin (r + 1)) (i : Fin r) : Ev r := face Δ l (l.succAbove i)

theorem normals_norm (l : Fin (r + 1)) (i : Fin r) : ‖normals Δ l i‖ = 1 := face_norm Δ (Fin.succAbove_ne l i)

theorem normals_pair (l : Fin (r + 1)) (i j : Fin r) (h : i ≠ j) : ⟪normals Δ l i, normals Δ l j⟫ = 1 / 2 :=
  face_pair Δ (Fin.succAbove_ne l i) (Fin.succAbove_ne l j) fun e => h (Fin.succAbove_right_injective e)

theorem normals_free (l : Fin (r + 1)) : LinearIndependent ℝ (normals Δ l) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h1 (j : Fin r) : g j / 2 + (∑ i, g i) / 2 = 0 := by
    have h2 : ⟪∑ i, g i • normals Δ l i, normals Δ l j⟫ = 0 := by rw [hg, inner_zero_left]
    rw [sum_inner, ← Finset.add_sum_erase _ _ (Finset.mem_univ j), real_inner_smul_left, real_inner_self_eq_norm_sq, normals_norm] at h2
    have h3 : ∑ i ∈ Finset.univ.erase j, ⟪g i • normals Δ l i, normals Δ l j⟫ = (∑ i ∈ Finset.univ.erase j, g i) / 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [real_inner_smul_left, normals_pair Δ l i j (Finset.ne_of_mem_erase hi)]; ring
    rw [h3] at h2
    rw [← Finset.add_sum_erase _ g (Finset.mem_univ j)]
    linarith
  have h4 : ∑ j, (g j / 2 + (∑ i, g i) / 2) = 0 := Finset.sum_eq_zero fun j _ => h1 j
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h4
  have h5 : (∑ i, g i) * (1 + r) = 0 := by linarith
  have h6 : ∑ i, g i = 0 := (mul_eq_zero.mp h5).resolve_right (by positivity)
  intro j
  have := h1 j
  rw [h6] at this; linarith

theorem cone_wide {l : Fin (r + 1)} {a : ℝ} {y : Ev r} (h : y ∉ wide (normals Δ l) a) : y ∈ Δ.cone l (-(√2 * a)) := by
  intro j hj
  obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
  have h1 : ⟪normals Δ l i, y⟫ ≤ a := not_lt.mp fun hh => h ⟨i, hh⟩
  rw [face_dir, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg 2)

/-- A product of functions of independent coordinates. -/
theorem pi_prod {n : ℕ} {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ] {h : Fin n → S → ℝ≥0∞} (hh : ∀ i, Measurable (h i)) :
    ∫⁻ x, ∏ i, h i (x i) ∂(Measure.pi fun _ : Fin n => μ) = ∏ i, ∫⁻ y, h i y ∂μ := by
  have hi : iIndepFun (fun i (x : Fin n → S) => h i (x i)) (Measure.pi fun _ : Fin n => μ) := iIndepFun_pi fun i => (hh i).aemeasurable
  rw [lintegral_prod_eq_prod_lintegral_of_indepFun _ _ hi fun i => (hh i).comp (measurable_pi_apply i)]
  exact Finset.prod_congr rfl fun i _ => (measurePreserving_eval (fun _ : Fin n => μ) i).lintegral_comp (hh i)

/-- The law of one row. -/
def rowLaw (d : ℕ) : Measure (Fin d → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance (d : ℕ) : IsProbabilityMeasure (rowLaw d) := inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin d => gaussianReal 0 1))

theorem rowLaw_int {d : ℕ} {h : Ev d → ℝ≥0∞} (hh : Measurable h) : ∫⁻ x, h (toLp 2 x) ∂(rowLaw d) = ∫⁻ x, h x ∂(stdGaussian (Ev d)) := by
  rw [← map_pi_eq_stdGaussian, lintegral_map hh (by fun_prop)]; rfl

/-- A product over the rows of a labelled sample. -/
theorem data_prod {n d : ℕ} {G : Fin (r + 1) → (Fin d → ℝ) → ℝ≥0∞} (hG : ∀ l, Measurable (G l)) :
    ∫⁻ p, ∏ i, G (p.1 i) (p.2 i) ∂(dataLaw r n d) = (∫⁻ l, ∫⁻ x, G l x ∂(rowLaw d) ∂(die r)) ^ n := by
  have hm : Measurable fun p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) => ∏ i, G (p.1 i) (p.2 i) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have h1 : Measurable fun p : Fin (r + 1) × (Fin d → ℝ) => G p.1 p.2 := measurable_from_prod_countable_right hG
    exact h1.comp (by fun_prop : Measurable fun p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) => (p.1 i, p.2 i))
  rw [dataLaw, lintegral_prod _ hm.aemeasurable]
  have h2 (l : Fin n → Fin (r + 1)) : ∫⁻ X, ∏ i, G (l i) (X i) ∂(gaussMatrix n d) = ∏ i, ∫⁻ x, G (l i) x ∂(rowLaw d) := pi_prod (μ := rowLaw d) fun i => hG (l i)
  simp_rw [h2]
  rw [pi_prod (h := fun _ l => ∫⁻ x, G l x ∂(rowLaw d)) fun _ => Measurable.of_discrete, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- A bounded second moment gives a positive probability. -/
theorem positive_chance {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {Z : Ω → ℝ≥0∞} (hZ : Measurable Z) (h1 : ∫⁻ ω, Z ω ∂μ = 1)
    {M : ℝ≥0} (hM : M ≠ 0) (h2 : ∫⁻ ω, Z ω ^ 2 ∂μ ≤ M) : (M : ℝ≥0∞)⁻¹ ≤ μ {ω | Z ω ≠ 0} := by
  have hS : MeasurableSet {ω | Z ω ≠ 0} := (hZ (measurableSet_singleton 0)).compl
  have hM' : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast hM
  have hpt (ω : Ω) : 2 * Z ω ≤ (M : ℝ≥0∞)⁻¹ * Z ω ^ 2 + M * {ω | Z ω ≠ 0}.indicator 1 ω := by
    by_cases h : Z ω = 0
    · simp [h]
    have e : {ω | Z ω ≠ 0}.indicator (1 : Ω → ℝ≥0∞) ω = 1 := indicator_of_mem h _
    rw [e, mul_one]
    rcases eq_or_ne (Z ω) ⊤ with ht | ht
    · rw [ht]; simp [ENNReal.mul_top]
    · lift Z ω to ℝ≥0 using ht with z
      rw [← ENNReal.coe_inv hM]
      norm_cast
      rw [← NNReal.coe_le_coe]; push_cast
      have hMp : (0:ℝ) < M := by exact_mod_cast pos_iff_ne_zero.mpr hM
      have : (M:ℝ)⁻¹ * z ^ 2 + M - 2 * z = (M:ℝ)⁻¹ * (z - M) ^ 2 := by field_simp; ring
      nlinarith [mul_nonneg (inv_pos.mpr hMp).le (sq_nonneg ((z:ℝ) - M))]
  have h3 : 2 ≤ 1 + M * μ {ω | Z ω ≠ 0} := by
    calc (2:ℝ≥0∞) = ∫⁻ ω, 2 * Z ω ∂μ := by rw [lintegral_const_mul _ hZ, h1, mul_one]
      _ ≤ ∫⁻ ω, ((M : ℝ≥0∞)⁻¹ * Z ω ^ 2 + M * {ω | Z ω ≠ 0}.indicator 1 ω) ∂μ := lintegral_mono hpt
      _ = (M : ℝ≥0∞)⁻¹ * ∫⁻ ω, Z ω ^ 2 ∂μ + M * μ {ω | Z ω ≠ 0} := by
          rw [lintegral_add_left ((hZ.pow_const 2).const_mul _), lintegral_const_mul _ (hZ.pow_const 2), lintegral_const_mul _ (measurable_one.indicator hS), lintegral_indicator_one hS]
      _ ≤ (M : ℝ≥0∞)⁻¹ * M + M * μ {ω | Z ω ≠ 0} := by gcongr
      _ = _ := by rw [ENNReal.inv_mul_cancel hM' ENNReal.coe_ne_top]
  have h4 : 1 ≤ M * μ {ω | Z ω ≠ 0} := by
    rw [show (2:ℝ≥0∞) = 1 + 1 by norm_num] at h3
    exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h3
  rw [ENNReal.inv_le_iff_le_mul (fun _ => hM') (fun h => absurd h ENNReal.coe_ne_top)]
  exact h4

/-- The second moment of a mean, as a mean over pairs. -/
theorem square_swap {D A : Type*} [MeasurableSpace D] [MeasurableSpace A] {ρ : Measure D} [IsProbabilityMeasure ρ] {σ : Measure A} [IsProbabilityMeasure σ]
    {P : D → A → ℝ≥0∞} (hP : Measurable fun q : D × A => P q.1 q.2) :
    ∫⁻ p, (∫⁻ U, P p U ∂σ) ^ 2 ∂ρ = ∫⁻ V, ∫⁻ U, ∫⁻ p, P p U * P p V ∂ρ ∂σ ∂σ := by
  have h1 (p : D) : (∫⁻ U, P p U ∂σ) ^ 2 = ∫⁻ V, ∫⁻ U, P p U * P p V ∂σ ∂σ := by
    have hPp : Measurable (P p) := hP.comp measurable_prodMk_left
    simp_rw [lintegral_mul_const _ hPp]
    rw [lintegral_const_mul _ hPp, _root_.sq]
  have hT : Measurable fun q : (D × A) × A => P q.1.1 q.2 * P q.1.1 q.1.2 :=
    (hP.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).mul (hP.comp measurable_fst)
  simp_rw [h1]
  rw [lintegral_lintegral_swap hT.lintegral_prod_right'.aemeasurable]
  refine lintegral_congr fun V => lintegral_lintegral_swap (Measurable.aemeasurable ?_)
  exact hT.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)

section Sample
variable {n d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] [BorelSpace (Matrix (Fin d) (Fin r) ℝ)]

set_option maxHeartbeats 1000000 in
/-- **Some frame fits every row with probability bounded below**, when the second moments over pairs of frames are bounded. -/
theorem fit_chance {σ : Measure (Matrix (Fin d) (Fin r) ℝ)} [IsProbabilityMeasure σ] (hσ : Projection.Rotation.Invariant σ) {a : ℝ} {f : Fin (r + 1) → Ev r → ℝ}
    (hf : ∀ l, Bdd (f l)) (hf0 : ∀ l y, 0 ≤ f l y) (hf1 : ∀ l, ∀ y ∈ wide (normals Δ l) a, f l y = 0) (hf2 : ∀ l, ∫ y, f l y ∂(stdGaussian (Ev r)) = 1)
    {M : ℝ≥0} (hM : M ≠ 0) (h : ∀ l, ∀ᵐ V ∂σ, ∫⁻ U, ENNReal.ofReal (Real.exp (n * (∫ x, f l (app Uᵀ x) * f l (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1))) ∂σ ≤ M) :
    (((r + 1) * M : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ dataLaw r n d {p | ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1 ∧ fitsBy Δ (-(√2 * a)) p U} := by
  have : SecondCountableTopology (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (SecondCountableTopology (Fin d → Fin r → ℝ))
  let φ (l : Fin (r + 1)) (U : Matrix (Fin d) (Fin r) ℝ) (x : Fin d → ℝ) : ℝ≥0∞ := ENNReal.ofReal (f l (app Uᵀ (toLp 2 x)))
  have hφ1 (l) : Measurable fun q : Matrix (Fin d) (Fin r) ℝ × (Fin d → ℝ) => φ l q.1 q.2 := by
    have hc : Continuous fun q : Matrix (Fin d) (Fin r) ℝ × (Fin d → ℝ) => app q.1ᵀ (toLp 2 q.2) :=
      app_cont.comp ((continuous_fst.matrix_transpose).prodMk ((PiLp.continuous_toLp 2 _).comp continuous_snd))
    exact ((hf l).1.comp hc.measurable).ennreal_ofReal
  have hφ2 (l U) : Measurable (φ l U) := (hφ1 l).comp measurable_prodMk_left
  let P (p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) (U : Matrix (Fin d) (Fin r) ℝ) : ℝ≥0∞ := ∏ i, φ (p.1 i) U (p.2 i)
  have hPm : Measurable fun q : ((Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) × Matrix (Fin d) (Fin r) ℝ => P q.1 q.2 := by
    refine Finset.measurable_prod _ fun i _ => ?_
    have h1 : Measurable fun q : Fin (r + 1) × (Matrix (Fin d) (Fin r) ℝ × (Fin d → ℝ)) => φ q.1 q.2.1 q.2.2 := measurable_from_prod_countable_right hφ1
    have h2 : Measurable fun p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) => (p.1 i, p.2 i) := by fun_prop
    exact h1.comp ((measurable_fst.comp (h2.comp measurable_fst)).prodMk (measurable_snd.prodMk (measurable_snd.comp (h2.comp measurable_fst))))
  let Z (p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) : ℝ≥0∞ := ∫⁻ U, P p U ∂σ
  have hZ : Measurable Z := hPm.lintegral_prod_right'
  have hone {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (l) : ∫⁻ x, φ l U x ∂(rowLaw d) = 1 := by
    have hm : Measurable fun x : Ev r => ENNReal.ofReal (f l x) := (hf l).1.ennreal_ofReal
    have hc := (row_law hU).lintegral_comp hm
    have h2 := rowLaw_int (h := fun x => ENNReal.ofReal (f l (app Uᵀ x))) (hm.comp (row_law hU).measurable)
    rw [show ∫⁻ x, φ l U x ∂(rowLaw d) = _ from h2, hc, ← ofReal_integral_eq_lintegral_ofReal (hf l).int (Eventually.of_forall (hf0 l)), hf2, ENNReal.ofReal_one]
  have hZ1 : ∫⁻ p, Z p ∂(dataLaw r n d) = 1 := by
    rw [lintegral_lintegral_swap hPm.aemeasurable]
    calc _ = ∫⁻ _, 1 ∂σ := by
          refine lintegral_congr_ae (hσ.frame.mono fun U hU => ?_)
          show ∫⁻ p, ∏ i, φ (p.1 i) U (p.2 i) ∂(dataLaw r n d) = 1
          rw [data_prod (G := fun l => φ l U) fun l => hφ2 l U]
          simp_rw [hone hU]; simp
      _ = 1 := by simp
  have hZ2 : ∫⁻ p, Z p ^ 2 ∂(dataLaw r n d) ≤ (((r + 1) * M : ℝ≥0) : ℝ≥0∞) := by
    let F (l : Fin (r + 1)) (V U : Matrix (Fin d) (Fin r) ℝ) : ℝ≥0∞ := ∫⁻ x, φ l U x * φ l V x ∂(rowLaw d)
    have hFm (l) : Measurable fun q : Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ => F l q.1 q.2 := by
      have h1 : Measurable fun q : (Matrix (Fin d) (Fin r) ℝ × Matrix (Fin d) (Fin r) ℝ) × (Fin d → ℝ) => φ l q.1.2 q.2 * φ l q.1.1 q.2 :=
        ((hφ1 l).comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)).mul ((hφ1 l).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
      exact h1.lintegral_prod_right'
    have hF {U V : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1) (hV : Vᵀ * V = 1) (l) :
        F l V U ^ n ≤ ENNReal.ofReal (Real.exp (n * (∫ x, f l (app Uᵀ x) * f l (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1))) := by
      have hb (W : Matrix (Fin d) (Fin r) ℝ) (hW : Wᵀ * W = 1) : Bdd fun x : Ev d => f l (app Wᵀ x) := ⟨(hf l).1.comp (row_law hW).measurable, (hf l).2.imp fun B hB x => hB _⟩
      have hbb := (hb U hU).mul (hb V hV)
      have h0 (x : Ev d) : 0 ≤ f l (app Uᵀ x) * f l (app Vᵀ x) := mul_nonneg (hf0 _ _) (hf0 _ _)
      have h1 : F l V U = ENNReal.ofReal (∫ x, f l (app Uᵀ x) * f l (app Vᵀ x) ∂(stdGaussian (Ev d))) := by
        rw [ofReal_integral_eq_lintegral_ofReal hbb.int (Eventually.of_forall h0), ← rowLaw_int hbb.1.ennreal_ofReal]
        exact lintegral_congr fun x => (ENNReal.ofReal_mul (hf0 _ _)).symm
      have h2 : 0 ≤ ∫ x, f l (app Uᵀ x) * f l (app Vᵀ x) ∂(stdGaussian (Ev d)) := integral_nonneg h0
      rw [h1, ← ENNReal.ofReal_pow h2, Real.exp_nat_mul]
      refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ h2 ?_ n)
      have := Real.add_one_le_exp (∫ x, f l (app Uᵀ x) * f l (app Vᵀ x) ∂(stdGaussian (Ev d)) - 1)
      linarith
    have hsum (V U : Matrix (Fin d) (Fin r) ℝ) : ∫⁻ p, P p U * P p V ∂(dataLaw r n d) ≤ ∑ l, F l V U ^ n := by
      have e : (fun p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) => P p U * P p V) = fun p => ∏ i, (φ (p.1 i) U (p.2 i) * φ (p.1 i) V (p.2 i)) := by
        funext p; exact Finset.prod_mul_distrib.symm
      rw [e, data_prod (G := fun l x => φ l U x * φ l V x) fun l => (hφ2 l U).mul (hφ2 l V)]
      obtain ⟨l₀, hl⟩ := Finite.exists_max fun l => F l V U
      have h1 : ∫⁻ l, F l V U ∂(die r) ≤ F l₀ V U := (lintegral_mono hl).trans (by simp)
      exact (pow_le_pow_left₀ zero_le h1 n).trans (Finset.single_le_sum (f := fun l => F l V U ^ n) (fun _ _ => zero_le) (Finset.mem_univ l₀))
    rw [square_swap hPm]
    calc _ ≤ ∫⁻ V, ∫⁻ U, ∑ l, F l V U ^ n ∂σ ∂σ := lintegral_mono fun V => lintegral_mono fun U => hsum V U
      _ = ∑ l, ∫⁻ V, ∫⁻ U, F l V U ^ n ∂σ ∂σ := by
          have h1 (V) (l) : Measurable fun U => F l V U ^ n := ((hFm l).comp measurable_prodMk_left).pow_const n
          have h2 (l) : Measurable fun V => ∫⁻ U, F l V U ^ n ∂σ := ((hFm l).pow_const n).lintegral_prod_right'
          simp_rw [lintegral_finsetSum _ fun l _ => h1 _ l]
          exact lintegral_finsetSum _ fun l _ => h2 l
      _ ≤ ∑ _l : Fin (r + 1), (M : ℝ≥0∞) := by
          refine Finset.sum_le_sum fun l _ => ?_
          calc _ ≤ ∫⁻ _, (M : ℝ≥0∞) ∂σ := by
                refine lintegral_mono_ae ?_
                filter_upwards [h l, hσ.frame] with V hV1 hV2
                exact (lintegral_mono_ae (hσ.frame.mono fun U hU => hF hU hV2 l)).trans hV1
            _ = _ := by simp
      _ = _ := by simp
  refine (positive_chance hZ hZ1 (by positivity) hZ2).trans (measure_mono fun p hp => ?_)
  have h1 : ∃ᵐ U ∂σ, P p U ≠ 0 := by
    by_contra hh
    refine hp ?_
    have : ∀ᵐ U ∂σ, P p U = 0 := (not_frequently.mp hh).mono fun U hU => not_not.mp hU
    show ∫⁻ U, P p U ∂σ = 0
    rw [lintegral_congr_ae this, lintegral_zero]
  obtain ⟨U, hU1, hU2⟩ := (h1.and_eventually hσ.frame).exists
  refine ⟨U, hU2, fun i => cone_wide Δ fun hi => hU1 ?_⟩
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  show ENNReal.ofReal (f (p.1 i) (app Uᵀ (toLp 2 (p.2 i)))) = 0
  have h3 : f (p.1 i) (app Uᵀ (toLp 2 (p.2 i))) = 0 := hf1 _ _ hi
  rw [h3, ENNReal.ofReal_zero]
end Sample

variable (hr : 0 < r) (W : Systems r (coin r)) (hP : PressureTheorem r)
include hP

/-- **Theorem 2, the lower bound on the unrestricted capacity**: `p α_all ≥ log a + log log a - C` for all large `a`, with
`p` the tail probability at `a` and margin `-√2 a`. -/
theorem all_le_tail : ∃ C : ℝ, ∀ᶠ a : ℝ in atTop, 0 < Real.log a + Real.log (Real.log a) - C ∧
    deltaAll Δ hr W (-(√2 * a)) ≤ tail a / (Real.log a + Real.log (Real.log a) - C) := by
  choose C₀ hC₀ using fun l => frame_moment hr (normals_free Δ l) (normals_norm Δ l) (normals_pair Δ l)
  obtain ⟨l₁, hl₁⟩ := Finite.exists_max C₀
  set C := C₀ l₁ with hC
  refine ⟨C + 1, ?_⟩
  have hlarge : ∀ᶠ a : ℝ in atTop, |C| + 2 ≤ Real.log a := Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [eventually_all.mpr fun l => hC₀ l C (hl₁ l), hlarge] with a h1 h2
  set A := Real.log a + Real.log (Real.log a) - C with hA
  have hL : 1 ≤ Real.log a := by linarith [abs_nonneg C]
  have hA1 : 1 < A := by linarith [Real.log_nonneg hL, le_abs_self C]
  rw [show Real.log a + Real.log (Real.log a) - (C + 1) = A - 1 by rw [hA]; ring]
  refine ⟨by linarith, ?_⟩
  by_contra hlt
  push Not at hlt
  have ht := tail_pos a
  set v := tail a / (A - 1) with hv
  have hv0 : 0 < v := div_pos ht (by linarith)
  choose f M hf hf0 hf1 hf2 hM hfd using h1
  obtain ⟨d, hd1, hd2, hd3⟩ := sizes r hv0
  have hsq : (√v) ^ 2 = v := Real.sq_sqrt hv0.le
  choose σ hσ1 hσ2 using fun k => haar_frame (hd1 k)
  have hα : Tendsto (fun k => ((k + 1 : ℕ) : ℝ) / d k) atTop (𝓝 v⁻¹) := (hd2.inv₀ hv0.ne').congr fun k => inv_div _ _
  have hn : ∀ᶠ k : ℕ in atTop, (1:ℝ) * k ≤ (k + 1 : ℕ) := Eventually.of_forall fun k => by push_cast; linarith
  obtain ⟨ε, hε, h4⟩ := (unrestricted Δ hr W one_pos hn (inv_pos.2 hv0) hα (by rw [hsq, inv_inv]) (Real.sqrt_pos.2 hv0) hσ2
    (hP (fun k => k + 1) d σ 1 v⁻¹ one_pos hn (inv_pos.2 hv0) hα hσ2) (-(√2 * a))).1 (by rwa [hsq])
  obtain ⟨l₂, hl₂⟩ := Finite.exists_max M
  set K : ℝ≥0 := ⟨M l₂, (hM l₂).le⟩ with hK
  have hK0 : K ≠ 0 := fun h => (hM l₂).ne' (congrArg NNReal.toReal h)
  have hrat : ∀ᶠ k : ℕ in atTop, ((k + 1 : ℕ) : ℝ) * tail a ≤ A * d k := by
    have h5 : v⁻¹ < A / tail a := by rw [hv, inv_div]; exact div_lt_div_of_pos_right (by linarith) ht
    filter_upwards [hα.eventually (gt_mem_nhds h5), hd3.eventually_gt_atTop 0] with k h6 h7
    have h8 : (0:ℝ) < d k := by exact_mod_cast h7
    rw [div_lt_div_iff₀ h8 ht] at h6
    exact h6.le
  have hlow : ∀ᶠ k : ℕ in atTop, (((r + 1) * K : ℝ≥0) : ℝ≥0∞)⁻¹ ≤ dataLaw r (k + 1) (d k)
      {p | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ shortfall Δ (-(√2 * a)) p.1 p.2 U ≤ ε} := by
    filter_upwards [hrat, hd3.eventually (eventually_all.mpr hfd)] with k h5 h6
    refine (fit_chance Δ (hσ2 k) hf hf0 hf1 hf2 hK0 fun l => ?_).trans (measure_mono fun p ⟨U, hU, hp⟩ => ⟨U, hU, (fits_shortfall Δ hp).trans_le hε.le⟩)
    refine (h6 l _ (Nat.cast_nonneg _) h5 (hσ2 k)).mono fun V hV => hV.trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    exact ENNReal.ofReal_le_ofReal (hl₂ l)
  have h5 := ge_of_tendsto h4 hlow
  rw [nonpos_iff_eq_zero, ENNReal.inv_eq_zero] at h5
  exact ENNReal.coe_ne_top h5

/-- **The thresholds are different for very negative margins.** -/
theorem all_lt_res (Z : Paths r) : ∀ᶠ t : ℝ in atBot, deltaAll Δ hr W t < deltaRes Δ hr Z t := by
  obtain ⟨C, hC⟩ := all_le_tail Δ hr W hP
  have h1 : ∀ᶠ a : ℝ in atTop, deltaAll Δ hr W (-(√2 * a)) < deltaRes Δ hr Z (-(√2 * a)) := by
    filter_upwards [hC, Real.tendsto_log_atTop.eventually_gt_atTop (|C| + 306 * (r + 1) + 1), eventually_ge_atTop (1:ℝ)] with a ⟨h2, h3⟩ h4 h5
    refine h3.trans_lt (lt_of_lt_of_le ?_ (res_ge_tail Δ hr Z h5))
    have h6 : 0 ≤ Real.log (Real.log a) := Real.log_nonneg (by linarith [abs_nonneg C, (Nat.cast_nonneg r : (0:ℝ) ≤ r)])
    exact div_lt_div_of_pos_left (tail_pos a) (by positivity) (by linarith [le_abs_self C])
  have h2 : Tendsto (fun t : ℝ => -t / √2) atBot atTop := tendsto_neg_atBot_atTop.atTop_div_const (by positivity)
  filter_upwards [h2.eventually h1] with t ht
  have e : -(√2 * (-t / √2)) = t := by field_simp
  rwa [e] at ht
end Multi
#print axioms Multi.fit_chance
#print axioms Multi.all_le_tail
#print axioms Multi.all_lt_res
