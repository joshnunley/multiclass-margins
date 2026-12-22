import Bands.PairBand
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-! The second moment of the Gaussian mass of feasible directions. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology ENNReal
namespace Band

variable {n m : ℕ} {a : ℝ}

/-- Two orthogonal unit directions give independent standard normals. -/
lemma pair_law (hm : 0 < m) {θ η : EuclideanSpace ℝ (Fin (m + 1))} (hθ : ‖θ‖ = 1) (hη : ‖η‖ = 1)
    (h : inner ℝ θ η = 0) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).map (fun x => (inner ℝ x θ, inner ℝ x η)) =
      (gaussianReal 0 1).prod (gaussianReal 0 1) := by
  set j : Fin (m + 1) := Fin.succ ⟨0, hm⟩ with hj
  have hj0 : (0 : Fin (m + 1)) ≠ j := (Fin.succ_ne_zero _).symm
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
    (ι := Fin (m + 1)) (E := EuclideanSpace ℝ (Fin (m + 1))) (by simp)
    (v := fun i => if i = 0 then θ else η) (s := {0, j}) (by
      constructor
      · rintro ⟨i, hi⟩
        simp only [Set.domRestrict_apply]
        split_ifs <;> assumption
      · rintro ⟨i, hi⟩ ⟨k, hk⟩ hik
        have hne : i ≠ k := fun e => hik (Subtype.ext e)
        clear hik
        simp only [Set.domRestrict_apply]
        rw [mem_insert_iff, mem_singleton_iff] at hi hk
        by_cases h0 : i = 0 <;> by_cases h1 : k = 0
        · exact absurd (h0.trans h1.symm) hne
        · simp only [if_pos h0, if_neg h1]; exact h
        · simp only [if_pos h1, if_neg h0, real_inner_comm]; exact h
        · exact absurd ((hi.resolve_left h0).trans (hk.resolve_left h1).symm) hne)
  have hb0 : b 0 = θ := by rw [hb 0 (by simp)]; simp
  have hbj : b j = η := by rw [hb j (by simp)]; simp [hj0.symm]
  have hc : ∀ (x : Fin (m + 1) → ℝ) i, inner ℝ (∑ k, x k • b k) (b i) = x i := fun x i => by
    rw [real_inner_comm]; exact b.orthonormal.inner_right_fintype x i
  rw [stdGaussian_eq_map_pi_orthonormalBasis b, Measure.map_map (by fun_prop) (by fun_prop)]
  have e : ((fun x : EuclideanSpace ℝ (Fin (m + 1)) => (inner ℝ x θ, inner ℝ x η)) ∘
      fun x : Fin (m + 1) → ℝ => ∑ i, x i • b i) =
      Prod.map id (fun y : Fin m → ℝ => y ⟨0, hm⟩) ∘
        MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) 0 := by
    funext x
    simp only [Function.comp_apply, ← hb0, ← hbj, hc]
    rfl
  rw [e, ← Measure.map_map (by fun_prop) (by fun_prop),
    (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => gaussianReal 0 1) 0).map_eq,
    ← Measure.map_prod_map _ _ measurable_id (measurable_pi_apply _), Measure.map_id,
    (measurePreserving_eval (fun _ : Fin m => gaussianReal 0 1) ⟨0, hm⟩).map_eq]

/-- One direction. -/
lemma one_out {θ : EuclideanSpace ℝ (Fin m)} (hθ : ‖θ‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin m))).real {x | |inner ℝ x θ| < a} = band a := by
  have h := inner_law θ
  rw [hθ, one_pow, Real.toNNReal_one] at h
  have e : {x : EuclideanSpace ℝ (Fin m) | |inner ℝ x θ| < a} =
      (fun x => inner ℝ x θ) ⁻¹' Ioo (-a) a := by ext x; simp [abs_lt]
  rw [measureReal_def, e, ← Measure.map_apply (by fun_prop) measurableSet_Ioo, h, band,
    measureReal_def]

/-- The probability that both projections miss the band. -/
def out (a q : ℝ) : ℝ := 1 - 2 * band a + both a q √(1 - q ^ 2)

lemma pair_out (hm : 0 < m) {θ θ' : EuclideanSpace ℝ (Fin (m + 1))} (hθ : ‖θ‖ = 1)
    (hθ' : ‖θ'‖ = 1) :
    (stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))).real
      {x | a ≤ |inner ℝ x θ| ∧ a ≤ |inner ℝ x θ'|} = out a (inner ℝ θ θ') := by
  set q : ℝ := inner ℝ θ θ' with hq
  set s := √(1 - q ^ 2) with hs
  set w := θ' - q • θ with hw
  have hq1 : q ^ 2 ≤ 1 := by
    have := abs_real_inner_le_norm θ θ'
    rw [hθ, hθ', one_mul] at this
    rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) this
  have hs2 : s ^ 2 = 1 - q ^ 2 := Real.sq_sqrt (by linarith)
  have hwθ : inner ℝ θ w = 0 := by
    rw [hw, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hθ, ← hq]; ring
  have hws : ‖w‖ = s := by
    have h1 : ‖w‖ ^ 2 = 1 - q ^ 2 := by
      rw [hw, norm_sub_sq_real, hθ', norm_smul, hθ, real_inner_smul_right, real_inner_comm, ← hq,
        Real.norm_eq_abs, mul_one, sq_abs]
      ring
    rw [hs, ← h1, Real.sqrt_sq (norm_nonneg _)]
  obtain ⟨η, hη, hθη, hη'⟩ : ∃ η : EuclideanSpace ℝ (Fin (m + 1)), ‖η‖ = 1 ∧ inner ℝ θ η = 0 ∧
      θ' = q • θ + s • η := by
    rcases eq_or_ne s 0 with h0 | h0
    · obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq (𝕜 := ℝ)
        (ι := Fin (m + 1)) (E := EuclideanSpace ℝ (Fin (m + 1))) (by simp) (v := fun _ => θ)
        (s := {0}) ⟨fun i => by simp [hθ], fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      have hb0 : b 0 = θ := hb 0 rfl
      refine ⟨b (Fin.succ ⟨0, hm⟩), b.orthonormal.1 _, ?_, ?_⟩
      · rw [← hb0]; exact b.orthonormal.2 (Fin.succ_ne_zero _).symm
      · have : w = 0 := by rw [← norm_eq_zero, hws, h0]
        rw [h0, zero_smul, add_zero]; exact sub_eq_zero.1 this
    · refine ⟨s⁻¹ • w, ?_, ?_, ?_⟩
      · rw [norm_smul, hws, norm_inv, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          inv_mul_cancel₀ h0]
      · rw [real_inner_smul_right, hwθ, mul_zero]
      · rw [smul_smul, mul_inv_cancel₀ h0, one_smul, hw]; abel
  set μ := stdGaussian (EuclideanSpace ℝ (Fin (m + 1)))
  set A := {x : EuclideanSpace ℝ (Fin (m + 1)) | |inner ℝ x θ| < a}
  set B := {x : EuclideanSpace ℝ (Fin (m + 1)) | |inner ℝ x θ'| < a}
  have hA : MeasurableSet A := measurableSet_lt (by fun_prop) measurable_const
  have hB : MeasurableSet B := measurableSet_lt (by fun_prop) measurable_const
  have h1 : {x : EuclideanSpace ℝ (Fin (m + 1)) | a ≤ |inner ℝ x θ| ∧ a ≤ |inner ℝ x θ'|} =
      (A ∪ B)ᶜ := by ext x; simp [A, B]
  have h2 : μ.real (A ∩ B) = both a q s := by
    have h3 : A ∩ B = (fun x => (inner ℝ x θ, inner ℝ x η)) ⁻¹'
        {z : ℝ × ℝ | |z.1| < a ∧ |q * z.1 + s * z.2| < a} := by
      ext x
      simp only [A, B, mem_inter_iff, mem_ofPred_eq, mem_preimage]
      rw [hη', inner_add_right, real_inner_smul_right, real_inner_smul_right]
    rw [h3, measureReal_def, ← Measure.map_apply (by fun_prop) (both_meas a q s),
      pair_law hm hθ hη hθη, both, measureReal_def]
  have h4 := measureReal_union_add_inter (μ := μ) (s := A) hB
  rw [h1, probReal_compl_eq_one_sub (hA.union hB), out, ← hs]
  rw [h2, one_out hθ, one_out hθ'] at h4
  linarith

lemma out_nonneg (hm : 0 < m) {θ θ' : EuclideanSpace ℝ (Fin (m + 1))} (hθ : ‖θ‖ = 1)
    (hθ' : ‖θ'‖ = 1) : 0 ≤ out a (inner ℝ θ θ') := by
  rw [← pair_out hm hθ hθ']; exact measureReal_nonneg

lemma out_meas (a : ℝ) : Measurable (out a) := by
  have hm : MeasurableSet {z : ℝ × ℝ × ℝ | |z.2.1| < a ∧ |z.1 * z.2.1 + √(1 - z.1 ^ 2) * z.2.2| < a} :=
    (measurableSet_lt (f := fun z : ℝ × ℝ × ℝ => |z.2.1|) (by fun_prop) measurable_const).inter
      (measurableSet_lt (f := fun z : ℝ × ℝ × ℝ => |z.1 * z.2.1 + √(1 - z.1 ^ 2) * z.2.2|)
        (by fun_prop) measurable_const)
  have h := (measurable_measure_prodMk_left (ν := (gaussianReal 0 1).prod (gaussianReal 0 1))
    hm).ennreal_toReal
  exact h.const_add (1 - 2 * band a)

/-! ### All rows -/

/-- All projections on the direction of `g` miss the band. -/
def Good (a : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin m)) (g : EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ i, a ≤ |inner ℝ (X i) (‖g‖⁻¹ • g)|

lemma dir_norm {g : EuclideanSpace ℝ (Fin m)} (hg : g ≠ 0) : ‖‖g‖⁻¹ • g‖ = 1 := by
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hg)]

lemma good_one {g : EuclideanSpace ℝ (Fin m)} (hg : g ≠ 0) :
    sample n m {X | Good a X g} = ENNReal.ofReal ((1 - band a) ^ n) := by
  have h : {X : Fin n → EuclideanSpace ℝ (Fin m) | Good a X g} =
      Set.pi univ fun _ => {x | |inner ℝ x (‖g‖⁻¹ • g)| < a}ᶜ := by
    ext X; simp [Good]
  have hm : MeasurableSet {x : EuclideanSpace ℝ (Fin m) | |inner ℝ x (‖g‖⁻¹ • g)| < a} :=
    measurableSet_lt (by fun_prop) measurable_const
  rw [h, sample, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ofReal_measureReal, probReal_compl_eq_one_sub hm, one_out (dir_norm hg),
    ENNReal.ofReal_pow (sub_nonneg.2 (band_le_one a))]

lemma good_two (hm : 0 < m) {g h : EuclideanSpace ℝ (Fin (m + 1))} (hg : g ≠ 0) (hh : h ≠ 0) :
    sample n (m + 1) {X | Good a X g ∧ Good a X h} =
      ENNReal.ofReal (out a (inner ℝ (‖g‖⁻¹ • g) h / ‖h‖) ^ n) := by
  have e : {X : Fin n → EuclideanSpace ℝ (Fin (m + 1)) | Good a X g ∧ Good a X h} =
      Set.pi univ fun _ => {x | a ≤ |inner ℝ x (‖g‖⁻¹ • g)| ∧ a ≤ |inner ℝ x (‖h‖⁻¹ • h)|} := by
    ext X; simp [Good, forall_and]
  have e2 : inner ℝ (‖g‖⁻¹ • g) h / ‖h‖ = inner ℝ (‖g‖⁻¹ • g) (‖h‖⁻¹ • h) := by
    rw [real_inner_smul_right, div_eq_inv_mul]
  rw [e, sample, Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ofReal_measureReal, pair_out hm (dir_norm hg) (dir_norm hh), e2,
    ENNReal.ofReal_pow (out_nonneg hm (dir_norm hg) (dir_norm hh))]

/-- A nonnegative variable is nonzero with probability at least `(E J) ^ 2 / E J ^ 2`. -/
lemma moment_ratio {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {J : Ω → ℝ≥0∞}
    (hJ : Measurable J) : (∫⁻ x, J x ∂μ) ^ 2 ≤ μ {x | J x ≠ 0} * ∫⁻ x, J x ^ 2 ∂μ := by
  have hA : MeasurableSet {x | J x ≠ 0} := hJ (measurableSet_singleton 0).compl
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hJ.aemeasurable
    ((measurable_const (a := (1 : ℝ≥0∞))).indicator hA).aemeasurable
  have e1 : ∀ x, (J * ({x | J x ≠ 0}.indicator fun _ => (1 : ℝ≥0∞))) x = J x := by
    intro x
    by_cases hx : J x = 0
    · rw [Pi.mul_apply, hx, zero_mul]
    · rw [Pi.mul_apply, indicator_of_mem (show x ∈ {x | J x ≠ 0} from hx), mul_one]
  have e2 : ∀ x, ({x | J x ≠ 0}.indicator (fun _ => (1 : ℝ≥0∞)) x) ^ (2 : ℝ) =
      {x | J x ≠ 0}.indicator (fun _ => 1) x := by
    intro x
    by_cases hx : x ∈ {x | J x ≠ 0}
    · rw [indicator_of_mem hx, ENNReal.one_rpow]
    · rw [indicator_of_notMem hx, ENNReal.zero_rpow_of_pos two_pos]
  simp_rw [e1, e2] at h
  rw [lintegral_indicator hA, setLIntegral_one] at h
  have e3 : ∀ y : ℝ≥0∞, (y ^ (1 / 2 : ℝ)) ^ 2 = y := fun y => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
  have e4 : ∀ x, J x ^ (2 : ℝ) = J x ^ 2 := fun x => ENNReal.rpow_two _
  simp_rw [e4] at h
  refine (pow_le_pow_left₀ zero_le h 2).trans (le_of_eq ?_)
  rw [mul_pow, e3, e3, mul_comm]

/-- The second moment method for the measure of a random set. -/
lemma random_set {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] (P : Measure Ω)
    (ν : Measure E) [SFinite P] [SFinite ν] {S : Set (Ω × E)} (hS : MeasurableSet S) :
    (∫⁻ g, P {X | (X, g) ∈ S} ∂ν) ^ 2 ≤ P {X | ν {g | (X, g) ∈ S} ≠ 0} *
      ∫⁻ g, ∫⁻ h, P {X | (X, g) ∈ S ∧ (X, h) ∈ S} ∂ν ∂ν := by
  set f : Ω → E → ℝ≥0∞ := fun X g => S.indicator (fun _ => 1) (X, g) with hf
  have hfm : Measurable (Function.uncurry f) := measurable_const.indicator hS
  have s1 : ∀ g, MeasurableSet {X | (X, g) ∈ S} := fun g => measurable_prodMk_right hS
  have s2 : ∀ X, MeasurableSet {g | (X, g) ∈ S} := fun X => measurable_prodMk_left hS
  have hJ : ∀ X, ν {g | (X, g) ∈ S} = ∫⁻ g, f X g ∂ν := by
    intro X
    rw [← setLIntegral_one, ← lintegral_indicator (s2 X)]
    rfl
  have h1 : ∫⁻ g, P {X | (X, g) ∈ S} ∂ν = ∫⁻ X, ν {g | (X, g) ∈ S} ∂P := by
    simp_rw [hJ]
    rw [lintegral_lintegral_swap hfm.aemeasurable]
    refine lintegral_congr fun g => ?_
    rw [← setLIntegral_one, ← lintegral_indicator (s1 g)]
    rfl
  have h2 : ∫⁻ X, ν {g | (X, g) ∈ S} ^ 2 ∂P =
      ∫⁻ g, ∫⁻ h, P {X | (X, g) ∈ S ∧ (X, h) ∈ S} ∂ν ∂ν := by
    have m3 : Measurable fun z : (Ω × E) × E => f z.1.1 z.1.2 * f z.1.1 z.2 :=
      (hfm.comp measurable_fst).mul
        (hfm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    have e1 : ∀ X, ν {g | (X, g) ∈ S} ^ 2 = ∫⁻ g, ∫⁻ h, f X g * f X h ∂ν ∂ν := by
      intro X
      have hX : Measurable (f X) := hfm.of_uncurry_left
      simp_rw [lintegral_const_mul _ hX]
      rw [lintegral_mul_const _ hX, sq, hJ]
    simp_rw [e1]
    rw [lintegral_lintegral_swap (f := fun X g => ∫⁻ h, f X g * f X h ∂ν)
      (Measurable.aemeasurable (m3.lintegral_prod_right'))]
    refine lintegral_congr fun g => ?_
    have m2 : Measurable fun z : Ω × E => f z.1 g * f z.1 z.2 :=
      m3.comp ((measurable_fst.prodMk measurable_const).prodMk measurable_snd)
    rw [lintegral_lintegral_swap m2.aemeasurable]
    refine lintegral_congr fun h => ?_
    have s3 : MeasurableSet {X | (X, g) ∈ S ∧ (X, h) ∈ S} := (s1 g).inter (s1 h)
    rw [← setLIntegral_one, ← lintegral_indicator s3]
    refine lintegral_congr fun X => ?_
    by_cases k1 : (X, g) ∈ S <;> by_cases k2 : (X, h) ∈ S <;> simp [hf, indicator, k1, k2]
  rw [h1, ← h2]
  exact moment_ratio P (measurable_measure_prodMk_left hS)

lemma direction_ne_zero : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))), g ≠ 0 := by
  suffices h0 : stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) {0} = 0 from
    measure_eq_zero_iff_ae_notMem.1 h0
  have h2 : ({0} : Set (EuclideanSpace ℝ (Fin (m + 1)))) ⊆
      (fun g => inner ℝ g (EuclideanSpace.single 0 (1 : ℝ))) ⁻¹' {0} := by
    rintro _ rfl; simp
  refine measure_mono_null h2 ?_
  rw [← Measure.map_apply (by fun_prop) (measurableSet_singleton _), inner_law]
  have : NullSingletonClass
      (gaussianReal 0 (‖EuclideanSpace.single (0 : Fin (m + 1)) (1 : ℝ)‖ ^ 2).toNNReal) :=
    nullSingletonClass_gaussianReal (by simp)
  exact measure_singleton _

lemma good_meas : MeasurableSet {z : (Fin n → EuclideanSpace ℝ (Fin m)) ×
    EuclideanSpace ℝ (Fin m) | Good a z.1 z.2} := by
  have : {z : (Fin n → EuclideanSpace ℝ (Fin m)) × EuclideanSpace ℝ (Fin m) | Good a z.1 z.2} =
      ⋂ i, {z | a ≤ |inner ℝ (z.1 i) (‖z.2‖⁻¹ • z.2)|} := by ext z; simp [Good]
  rw [this]
  refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
  exact (Measurable.inner ((measurable_pi_apply i).comp measurable_fst)
    (measurable_snd.norm.inv.smul measurable_snd)).abs

/-- **Second moment bound.** -/
theorem second_moment_bound (hm : 0 < m) :
    ENNReal.ofReal ((1 - band a) ^ n) ^ 2 ≤
      sample n (m + 1) {X | Feasible a X} *
        ∫⁻ t, ENNReal.ofReal (out a (t * cosine t) ^ n) *
          ENNReal.ofReal (√m * cosine t ^ (m + 1)) := by
  have h := random_set (sample n (m + 1)) (stdGaussian (EuclideanSpace ℝ (Fin (m + 1))))
    (good_meas (n := n) (m := m + 1) (a := a))
  have h1 : ∫⁻ g, sample n (m + 1) {X | Good a X g} ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) =
      ENNReal.ofReal ((1 - band a) ^ n) := by
    rw [lintegral_congr_ae (direction_ne_zero.mono fun g hg => good_one hg), lintegral_const,
      measure_univ, mul_one]
  have h2 : ∀ᵐ g ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))),
      ∫⁻ h, sample n (m + 1) {X | Good a X g ∧ Good a X h}
        ∂stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) ≤
      ∫⁻ t, ENNReal.ofReal (out a (t * cosine t) ^ n) *
        ENNReal.ofReal (√m * cosine t ^ (m + 1)) := by
    filter_upwards [direction_ne_zero] with g hg
    rw [lintegral_congr_ae (direction_ne_zero.mono fun h hh => good_two hm hg hh)]
    exact angle_law (F := fun q => ENNReal.ofReal (out a q ^ n))
      ((out_meas a).pow_const n).ennreal_ofReal hm (dir_norm hg)
  have h3 : {X : Fin n → EuclideanSpace ℝ (Fin (m + 1)) |
      stdGaussian (EuclideanSpace ℝ (Fin (m + 1))) {g | Good a X g} ≠ 0} ⊆
      {X | Feasible a X} := by
    intro X hX
    by_contra hno
    refine hX (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [direction_ne_zero] with g hg hgood
    exact hno ⟨_, dir_norm hg, hgood⟩
  have h4 := lintegral_mono_ae h2
  rw [lintegral_const, measure_univ, mul_one] at h4
  simp only [mem_ofPred_eq] at h
  rw [h1] at h
  exact h.trans (mul_le_mul' (measure_mono h3) h4)

end Band
