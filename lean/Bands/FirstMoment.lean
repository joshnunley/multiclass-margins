import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Bands.Counting

/-! Counting active rows. If some unit vector keeps all projections outside `(-a, a)` then so does
a vector of norm at most one which is determined by at most `d` rows and their signs. The other
rows are independent of it. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped Topology ENNReal
namespace Band

variable {n d : ℕ} {a : ℝ}

/-- Independent standard Gaussian rows. -/
def sample (n d : ℕ) : Measure (Fin n → EuclideanSpace ℝ (Fin d)) :=
  Measure.pi fun _ => stdGaussian (EuclideanSpace ℝ (Fin d))

instance : IsProbabilityMeasure (sample n d) := by unfold sample; infer_instance

/-- Some direction has all projections outside the band. -/
def Feasible (a : ℝ) (X : Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∃ q : EuclideanSpace ℝ (Fin d), ‖q‖ = 1 ∧ ∀ i, a ≤ |inner ℝ (X i) q|

/-- The Gaussian mass of the band. -/
def band (a : ℝ) : ℝ := (gaussianReal 0 1).real (Ioo (-a) a)

lemma band_nonneg (a : ℝ) : 0 ≤ band a := measureReal_nonneg
lemma band_le_one (a : ℝ) : band a ≤ 1 := measureReal_le_one

/-! ### The minimum norm solution -/

section Point
variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The vector in the span of `Y` with inner products `s`. -/
def point (s : κ → ℝ) (Y : κ → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  ∑ i, ((gram ℝ Y)⁻¹ *ᵥ s) i • Y i

lemma point_measurable (s : κ → ℝ) :
    Measurable (point s : (κ → EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)) := by
  have hg : Continuous fun Y : κ → EuclideanSpace ℝ (Fin d) => gram ℝ Y :=
    continuous_matrix fun i j => by simp only [gram_apply]; fun_prop
  unfold point
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.fun_smul ?_ (measurable_pi_apply i)
  simp only [mulVec, dotProduct, inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.mul_const (Measurable.mul ?_ ?_) _
  · exact hg.matrix_det.measurable.inv
  · exact (hg.matrix_adjugate.matrix_elem i j).measurable

/-- A vector in the span of independent vectors is recovered from its inner products. -/
lemma point_eq {s : κ → ℝ} {Y : κ → EuclideanSpace ℝ (Fin d)} {v : EuclideanSpace ℝ (Fin d)}
    (hY : LinearIndependent ℝ Y) (hv : v ∈ Submodule.span ℝ (range Y))
    (hs : ∀ i, inner ℝ (Y i) v = s i) : point s Y = v := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hv
  have h1 : gram ℝ Y *ᵥ c = s := by
    funext i
    rw [← hs i, inner_sum]
    simp only [mulVec, dotProduct, gram_apply, real_inner_smul_right]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h2 : IsUnit (gram ℝ Y).det := (det_gram_ne_zero_iff_linearIndependent.2 hY).isUnit
  rw [point, ← h1, mulVec_mulVec, nonsing_inv_mul _ h2, one_mulVec]

end Point

/-- Signed targets. -/
def signs {κ : Type*} (a : ℝ) (σ : κ → Bool) (i : κ) : ℝ := bif σ i then a else -a

/-- A solution is determined by a small set of rows and their signs. -/
theorem active {X : Fin n → EuclideanSpace ℝ (Fin d)} (h : Feasible a X) :
    ∃ (J : Finset (Fin n)) (σ : {i // i ∈ J} → Bool), J.card ≤ d ∧
      ‖point (signs a σ) fun j : {i // i ∈ J} => X j‖ ≤ 1 ∧
      ∀ i, i ∉ J → a ≤ |inner ℝ (X i) (point (signs a σ) fun j : {i // i ∈ J} => X j)| := by
  obtain ⟨q, hq, hX⟩ := h
  -- signed constraints
  set τ : Fin n → ℝ := fun i => if 0 ≤ inner ℝ (X i) q then 1 else -1 with hτ
  have hτ2 : ∀ i, τ i = 1 ∨ τ i = -1 := fun i => by
    simp only [hτ]; split_ifs <;> simp
  set C : Set (EuclideanSpace ℝ (Fin d)) := {v | ∀ i, a ≤ τ i * inner ℝ (X i) v} with hC
  have hqC : q ∈ C := fun i => by
    have := hX i
    simp only [hτ]
    split_ifs with h
    · rwa [abs_of_nonneg h, ← one_mul (inner ℝ (X i) q)] at this
    · rwa [abs_of_neg (not_le.1 h), ← neg_one_mul] at this
  have hcl : IsClosed C := by
    simp only [hC, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le continuous_const (by fun_prop)
  have hconv : Convex ℝ C := by
    intro x hx y hy s t hs ht hst i
    have h1 := mul_le_mul_of_nonneg_left (hx i) hs
    have h2 := mul_le_mul_of_nonneg_left (hy i) ht
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    have : a = s * a + t * a := by rw [← add_mul, hst, one_mul]
    linarith
  obtain ⟨v, hv, hmin⟩ := exists_norm_eq_iInf_of_complete_convex ⟨q, hqC⟩ hcl.isComplete hconv 0
  have hvar := (norm_eq_iInf_iff_real_inner_le_zero hconv hv).1 hmin
  have hv1 : ‖v‖ ≤ 1 := by
    have h1 := hvar q hqC
    rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
    have h2 := real_inner_le_norm v q
    rw [hq, mul_one] at h2
    by_contra! h3
    nlinarith
  -- the active rows span the solution
  set A : Set (Fin n) := {i | τ i * inner ℝ (X i) v = a} with hA
  set K := Submodule.span ℝ (X '' A)
  have hvK : v ∈ K := by
    set w := v - K.starProjection v with hw
    have hwK : ∀ i ∈ A, inner ℝ (X i) w = 0 := fun i hi =>
      Submodule.sub_starProjection_mem_orthogonal v _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    have hww : inner ℝ v w = ‖w‖ ^ 2 := by
      have h1 : inner ℝ (K.starProjection v) w = 0 :=
        Submodule.sub_starProjection_mem_orthogonal v _ (Submodule.starProjection_apply_mem K v)
      have h2 : v = w + K.starProjection v := by rw [hw]; abel
      conv_lhs => rw [h2]
      rw [inner_add_left, h1, add_zero, real_inner_self_eq_norm_sq]
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, v - t • w ∈ C := by
      refine eventually_all.2 fun i => ?_
      by_cases hi : i ∈ A
      · refine Eventually.of_forall fun t => ?_
        rw [inner_sub_right, real_inner_smul_right, hwK i hi, mul_zero, sub_zero]
        exact (hv i)
      · have h1 : a < τ i * inner ℝ (X i) v := lt_of_le_of_ne (hv i) (Ne.symm hi)
        have h2 : Tendsto (fun t : ℝ => τ i * inner ℝ (X i) (v - t • w)) (𝓝[>] 0)
            (𝓝 (τ i * inner ℝ (X i) (v - (0 : ℝ) • w))) :=
          (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
        rw [zero_smul, sub_zero] at h2
        exact (h2.eventually_const_lt h1).mono fun t ht => ht.le
    obtain ⟨t, ht, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
    have h1 := hvar _ ht
    rw [zero_sub, sub_sub_cancel_left, inner_neg_neg, real_inner_smul_right, hww] at h1
    have h2 : ‖w‖ ^ 2 ≤ 0 := by
      by_contra! h; exact absurd h1 (not_le.2 (mul_pos ht0 h))
    have h3 : w = 0 := by
      rw [← norm_eq_zero]; exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h2 (sq_nonneg _))
    rw [hw, sub_eq_zero] at h3
    rw [h3]; exact Submodule.starProjection_apply_mem K v
  -- independent active rows
  obtain ⟨b, hbA, -, hb, hli⟩ :=
    exists_linearIndepOn_extension (K := ℝ) (v := X) (linearIndepOn_empty ℝ X) (empty_subset A)
  classical
  set J := b.toFinset with hJ
  have hmem : ∀ i, i ∈ J ↔ i ∈ b := fun i => by rw [hJ, mem_toFinset]
  have hli' : LinearIndependent ℝ fun j : {i // i ∈ J} => X j :=
    hli.comp (fun j : {i // i ∈ J} => (⟨j.1, (hmem _).1 j.2⟩ : b)) fun x y hxy =>
      Subtype.ext (congrArg (fun z : b => z.1) hxy)
  have hsp : v ∈ Submodule.span ℝ (range fun j : {i // i ∈ J} => X j) := by
    have h1 : K ≤ Submodule.span ℝ (X '' b) := Submodule.span_le.2 hb
    have h2 : X '' b = range fun j : {i // i ∈ J} => X j := by
      ext x; constructor
      · rintro ⟨i, hi, rfl⟩; exact ⟨⟨i, (hmem i).2 hi⟩, rfl⟩
      · rintro ⟨i, rfl⟩; exact ⟨i, (hmem i).1 i.2, rfl⟩
    rw [← h2]; exact h1 hvK
  have hpt : point (signs a fun j : {i // i ∈ J} => decide (0 ≤ inner ℝ (X j) q))
      (fun j : {i // i ∈ J} => X j) = v := by
    refine point_eq hli' hsp fun i => ?_
    have h1 : τ i * inner ℝ (X i) v = a := hbA ((hmem i).1 i.2)
    simp only [hτ] at h1
    simp only [signs]
    split_ifs at h1 with h
    · rw [decide_eq_true h, cond_true]; linarith
    · rw [decide_eq_false h, cond_false]; linarith
  refine ⟨J, _, ?_, hpt ▸ hv1, fun i _ => ?_⟩
  · have := hli'.fintype_card_le_finrank
    rwa [Fintype.card_coe, finrank_euclideanSpace, Fintype.card_fin] at this
  · rw [hpt]
    have h1 := hv i
    rcases hτ2 i with h | h <;> rw [h] at h1
    · rw [one_mul] at h1; exact h1.trans (le_abs_self _)
    · rw [neg_one_mul] at h1; exact h1.trans (neg_le_abs _)

/-! ### Independence of the remaining rows -/

lemma inner_law (v : EuclideanSpace ℝ (Fin d)) :
    (stdGaussian (EuclideanSpace ℝ (Fin d))).map (fun x => inner ℝ x v) =
      gaussianReal 0 (‖v‖ ^ 2).toNNReal := by
  have h := IsGaussian.map_eq_gaussianReal (μ := stdGaussian (EuclideanSpace ℝ (Fin d)))
    (innerSL ℝ v)
  rw [integral_strongDual_stdGaussian, variance_dual_stdGaussian, innerSL_apply_norm] at h
  rw [← h]
  congr 1
  funext x
  rw [innerSL_apply_apply, real_inner_comm]

lemma scaled_law (s : ℝ) :
    (gaussianReal 0 1).map (fun x => s * x) = gaussianReal 0 (s ^ 2).toNNReal := by
  rw [gaussianReal_map_const_mul, mul_zero, mul_one]
  congr 1
  exact NNReal.eq (by rw [Real.coe_toNNReal _ (sq_nonneg s)]; rfl)

/-- A direction of norm at most one misses the band with probability at most `1 - band a`. -/
lemma miss_one {v : EuclideanSpace ℝ (Fin d)} (hv : ‖v‖ ≤ 1) :
    stdGaussian (EuclideanSpace ℝ (Fin d)) {x | a ≤ |inner ℝ x v|} ≤
      ENNReal.ofReal (1 - band a) := by
  have hm : MeasurableSet {y : ℝ | a ≤ |y|} := measurableSet_le measurable_const (by fun_prop)
  have h1 : {x : EuclideanSpace ℝ (Fin d) | a ≤ |inner ℝ x v|} =
      (fun x => inner ℝ x v) ⁻¹' {y : ℝ | a ≤ |y|} := rfl
  rw [h1, ← Measure.map_apply (by fun_prop) hm, inner_law, ← scaled_law,
    Measure.map_apply (by fun_prop) hm]
  have h2 : (gaussianReal 0 1) (Ioo (-a) a)ᶜ = ENNReal.ofReal (1 - band a) := by
    rw [band, ← probReal_compl_eq_one_sub measurableSet_Ioo, ofReal_measureReal]
  rw [← h2]
  refine measure_mono fun x hx => ?_
  have hx : a ≤ |‖v‖ * x| := hx
  rw [mem_compl_iff, mem_Ioo, ← abs_lt, not_lt]
  rw [abs_mul, abs_norm] at hx
  exact hx.trans (mul_le_of_le_one_left (abs_nonneg x) hv)

lemma miss_rows (J : Finset (Fin n)) (σ : {i // i ∈ J} → Bool) :
    sample n d {X | ‖point (signs a σ) fun j : {i // i ∈ J} => X j‖ ≤ 1 ∧
      ∀ i, i ∉ J → a ≤ |inner ℝ (X i) (point (signs a σ) fun j : {i // i ∈ J} => X j)|} ≤
      ENNReal.ofReal ((1 - band a) ^ (n - J.card)) := by
  set P := point (d := d) (signs a σ)
  have hP : Measurable P := point_measurable _
  set S : Set (({i // i ∈ J} → EuclideanSpace ℝ (Fin d)) × ({i // i ∉ J} → EuclideanSpace ℝ (Fin d))) :=
    {z | ‖P z.1‖ ≤ 1 ∧ ∀ i, a ≤ |inner ℝ (z.2 i) (P z.1)|} with hS
  have hSm : MeasurableSet S := by
    have e : S = {z | ‖P z.1‖ ≤ 1} ∩ ⋂ i, {z | a ≤ |inner ℝ (z.2 i) (P z.1)|} := by
      ext z; simp [hS]
    rw [e]
    refine (measurableSet_le (hP.comp measurable_fst).norm measurable_const).inter ?_
    refine MeasurableSet.iInter fun i => measurableSet_le measurable_const ?_
    exact (Measurable.inner ((measurable_pi_apply i).comp measurable_snd)
      (hP.comp measurable_fst)).abs
  have h1 := (measurePreserving_piEquivPiSubtypeProd
    (fun _ : Fin n => stdGaussian (EuclideanSpace ℝ (Fin d))) (· ∈ J)).measure_preimage
      hSm.nullMeasurableSet
  have h2 : (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin n => EuclideanSpace ℝ (Fin d))
      (· ∈ J)) ⁻¹' S = {X | ‖P fun j : {i // i ∈ J} => X j‖ ≤ 1 ∧
      ∀ i, i ∉ J → a ≤ |inner ℝ (X i) (P fun j : {i // i ∈ J} => X j)|} := by
    ext X
    simp only [mem_preimage, hS, mem_ofPred_eq, Subtype.forall]
    rfl
  rw [← h2, sample, h1, Measure.prod_apply hSm]
  refine (lintegral_mono (g := fun _ => ENNReal.ofReal ((1 - band a) ^ (n - J.card)))
    fun Y => ?_).trans (by simp)
  by_cases hY : ‖P Y‖ ≤ 1
  · have h3 : Prod.mk Y ⁻¹' S = Set.pi univ fun _ => {x | a ≤ |inner ℝ x (P Y)|} := by
      ext Z; simp [hS, hY]
    rw [h3, Measure.pi_pi]
    refine (Finset.prod_le_prod' fun i _ => miss_one hY).trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_fin, ENNReal.ofReal_pow (sub_nonneg.2 (band_le_one a))]
  · have h3 : Prod.mk Y ⁻¹' S = ∅ := by ext Z; simp [hS, hY]
    rw [h3, measure_empty]; exact zero_le

/-- **First moment bound.** -/
theorem first_moment (hd : 0 < d) (hn : d ≤ n) :
    sample n d {X | Feasible a X} ≤
      ENNReal.ofReal ((2 * Real.exp 1 * n / d) ^ d * Real.exp (-((n - d : ℕ) : ℝ) * band a)) := by
  set B : (J : Finset (Fin n)) → ({i // i ∈ J} → Bool) →
      Set (Fin n → EuclideanSpace ℝ (Fin d)) := fun J σ =>
    {X | ‖point (signs a σ) fun j : {i // i ∈ J} => X j‖ ≤ 1 ∧
      ∀ i, i ∉ J → a ≤ |inner ℝ (X i) (point (signs a σ) fun j : {i // i ∈ J} => X j)|}
  have hb0 : 0 ≤ 1 - band a := sub_nonneg.2 (band_le_one a)
  have h1 : {X | Feasible a X} ⊆
      ⋃ j ∈ Finset.range (d + 1), ⋃ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
        ⋃ σ, B J σ := by
    intro X hX
    obtain ⟨J, σ, hJ, h2⟩ := active hX
    simp only [mem_iUnion]
    exact ⟨J.card, Finset.mem_range.2 (Nat.lt_succ_of_le hJ), J,
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, σ, h2⟩
  have h2 : ∀ j ∈ Finset.range (d + 1), ∀ J ∈ Finset.powersetCard j (Finset.univ : Finset (Fin n)),
      sample n d (⋃ σ, B J σ) ≤ ENNReal.ofReal (2 ^ j * (1 - band a) ^ (n - d)) := by
    intro j hj J hJ
    have hJ' : J.card = j := (Finset.mem_powersetCard.1 hJ).2
    refine (measure_iUnion_fintype_le _ _).trans ((Finset.sum_le_sum fun σ _ =>
      miss_rows J σ).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe,
      hJ', nsmul_eq_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
      ENNReal.ofReal_ofNat]
    push_cast
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    exact pow_le_pow_of_le_one hb0 (by linarith [band_nonneg a])
      (Nat.sub_le_sub_left (Nat.le_of_lt_succ (Finset.mem_range.1 hj)) n)
  refine (measure_mono h1).trans ((measure_biUnion_finset_le _ _).trans
    ((Finset.sum_le_sum fun j hj => (measure_biUnion_finset_le _ _).trans
      (Finset.sum_le_sum (h2 j hj))).trans ?_))
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  have h3 : ∀ j, (n.choose j : ℝ≥0∞) * ENNReal.ofReal (2 ^ j * (1 - band a) ^ (n - d)) =
      ENNReal.ofReal (2 ^ j * (n.choose j : ℝ) * (1 - band a) ^ (n - d)) := by
    intro j
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  simp only [h3]
  rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => mul_nonneg (by positivity) (pow_nonneg hb0 _),
    ← Finset.sum_mul]
  exact ENNReal.ofReal_le_ofReal (union_estimate hd hn (band_le_one a))

end Band
