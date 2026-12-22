import Pursuit.LogMean
import Pursuit.Gradient
import Mathlib.Analysis.Convex.Approximation
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.InnerProductSpace.PiL2
/-! From log integrals to realizable averages. If the log integrals of all
linear combinations of finitely many averages converge to a function with a
quadratic upper bound, then every vector satisfying the maximum tests is
approached by the averages at some point. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Law

/-- A convex function whose second differences are at most quadratic is
differentiable, with a quadratic error. -/
theorem convex_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} (hf : ConvexOn ℝ univ f) {C : ℝ}
    (hC : ∀ x k, f (x + k) + f (x - k) - 2 * f x ≤ C * ‖k‖ ^ 2) :
    ∃ D : E → E →L[ℝ] ℝ, ∀ x, HasFDerivAt f (D x) x ∧ ∀ k, f (x + k) ≤ f x + D x k + C * ‖k‖ ^ 2 := by
  have hcont : Continuous f := hf.locallyLipschitz.continuous
  have : ProperSpace (E →L[ℝ] ℝ) := FiniteDimensional.proper ℝ _
  have main (x : E) : ∃ ℓ : E →L[ℝ] ℝ, ∀ k, f x + ℓ k ≤ f (x + k) := by
    obtain ⟨M, hM⟩ := (isCompact_closedBall x 1).exists_bound_of_continuousOn hcont.continuousOn
    have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (by simp))
    have ex (n : ℕ) : ∃ ℓ ∈ Metric.closedBall (0 : E →L[ℝ] ℝ) (2 * M + 1), ∀ k, f x - 1 / ((n:ℝ) + 1) + ℓ k ≤ f (x + k) := by
      have hn : 0 < 1 / ((n:ℝ) + 1) := Nat.one_div_pos_of_nat
      have hn1 : 1 / ((n:ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      obtain ⟨ℓ, c, h1, h2⟩ := hf.exists_affine_le_of_lt (𝕜 := ℝ) (x := x) (a := f x - 1 / ((n:ℝ) + 1))
        (mem_univ x) (by linarith) isClosed_univ (hcont.lowerSemicontinuous.lowerSemicontinuousOn _)
      have h3 (k : E) : f x - 1 / ((n:ℝ) + 1) + ℓ k ≤ f (x + k) := by
        have := h1 ⟨x + k, mem_univ _⟩
        simp only [RCLike.re_to_real, Pi.add_apply, domRestrict_apply, Function.comp, Function.const_apply,
          map_add] at this h2
        linarith
      refine ⟨ℓ, ?_, h3⟩
      rw [mem_closedBall_zero_iff]
      have bound (z : E) (hz : ‖z‖ ≤ 1) : ℓ z ≤ 2 * M + 1 := by
        have a := h3 z
        have b := (abs_le.mp (hM (x + z) (by simpa using hz))).2
        have d := (abs_le.mp (hM x (by simp))).1
        linarith
      refine ContinuousLinearMap.opNorm_le_of_unit_norm (by linarith) fun z hz => ?_
      rw [Real.norm_eq_abs, abs_le]
      constructor
      · have := bound (-z) (by rw [norm_neg, hz]); rw [map_neg] at this; linarith
      · exact bound z hz.le
    choose ℓ hℓ h using ex
    obtain ⟨l, -, φ, hφ, hl⟩ := (isCompact_closedBall _ _).tendsto_subseq hℓ
    refine ⟨l, fun k => ?_⟩
    have h1 : Tendsto (fun n => f x - 1 / ((φ n : ℝ) + 1) + ℓ (φ n) k) atTop (𝓝 (f x - 0 + l k)) :=
      ((tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop))).add
        (((ContinuousLinearMap.apply ℝ ℝ k).continuous.tendsto l).comp hl)
    rw [sub_zero] at h1
    exact le_of_tendsto' h1 fun n => h (φ n) k
  choose D hD using main
  have up (x k : E) : f (x + k) ≤ f x + D x k + C * ‖k‖ ^ 2 := by
    have a := hC x k
    have b := hD x (-k)
    rw [map_neg, show x + -k = x - k from (sub_eq_add_neg x k).symm] at b
    linarith
  refine ⟨D, fun x => ⟨?_, up x⟩⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  refine Asymptotics.IsBigO.trans_isLittleO (g := fun k : E => ‖k‖ ^ 2) ?_ ?_
  · refine Asymptotics.IsBigO.of_bound |C| (Eventually.of_forall fun k => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖k‖), abs_le]
    have h1 := up x k
    have h2 := hD x k
    have h3 := mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg ‖k‖)
    have h4 : 0 ≤ |C| * ‖k‖ ^ 2 := by positivity
    constructor <;> linarith
  · exact Asymptotics.isLittleO_norm_pow_id one_lt_two

section
variable {Q : Type*} [MeasurableSpace Q] {σ : Measure Q} [IsProbabilityMeasure σ] {n : ℝ}

theorem lm_exp (hn : 0 < n) {a : Q → ℝ} (ha : Bdd a) :
    ∫ q, Real.exp (n * a q) ∂σ = Real.exp (n * lm n σ a) := by
  rw [lm, if_neg hn.ne', ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, Real.exp_log (exp_int_pos ha)]

theorem lm_shift (hn : 0 ≤ n) {a : Q → ℝ} (ha : Bdd a) (c : ℝ) :
    lm n σ (fun q => a q + c) = lm n σ a + c := by
  apply le_antisymm (lm_le hn (ha.add (Bdd.const c)) ha fun g => le_rfl)
  have := lm_le (γ := σ) hn ha (ha.add (Bdd.const c)) (c := -c) fun g => by linarith
  linarith

theorem lm_convex (hn : 0 < n) {u v : Q → ℝ} (hu : Bdd u) (hv : Bdd v) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a + b = 1) : lm n σ (fun q => a * u q + b * v q) ≤ a * lm n σ u + b * lm n σ v := by
  have hs : Bdd (fun q => a * u q + b * v q) := ((Bdd.const a).mul hu).add ((Bdd.const b).mul hv)
  set U := lm n σ u
  set V := lm n σ v
  have h1 : ∫ q, Real.exp (n * (a * u q + b * v q + -(a * U + b * V))) ∂σ ≤ 1 := by
    have e1 : Integrable (fun q => a * Real.exp (n * (u q + -U)) + b * Real.exp (n * (v q + -V))) σ :=
      (((hu.add (Bdd.const _)).exp n).int.const_mul a).add (((hv.add (Bdd.const _)).exp n).int.const_mul b)
    calc _ ≤ ∫ q, (a * Real.exp (n * (u q + -U)) + b * Real.exp (n * (v q + -V))) ∂σ := by
          refine integral_mono ((hs.add (Bdd.const _)).exp n).int e1 fun q => ?_
          have := convexOn_exp.2 (mem_univ (n * (u q + -U))) (mem_univ (n * (v q + -V))) ha hb hab
          simp only [smul_eq_mul] at this
          refine le_trans (le_of_eq ?_) this
          congr 1; ring
      _ = 1 := by
          rw [integral_add (((hu.add (Bdd.const _)).exp n).int.const_mul a)
            (((hv.add (Bdd.const _)).exp n).int.const_mul b), integral_const_mul, integral_const_mul,
            lm_exp hn (hu.add (Bdd.const _)), lm_exp hn (hv.add (Bdd.const _)), lm_shift hn.le hu,
            lm_shift hn.le hv]
          simp [U, V, hab]
  rw [lm_exp hn (hs.add (Bdd.const _)), lm_shift hn.le hs, Real.exp_le_one_iff] at h1
  have := nonpos_of_mul_nonpos_right h1 hn
  linarith

/-- If perturbing the exponent by each coordinate moves the log integral as
predicted by `y`, some point has all its averages near `y`. -/
theorem finite_tilt {J : Type*} [Fintype J] (hn : 0 < n) {a : Q → ℝ} (ha : Bdd a) {e : Q → J → ℝ}
    (he : ∀ i, Bdd fun q => e q i) {A : Set Q} (hA : ∀ᵐ q ∂σ, q ∈ A) (y : J → ℝ) {η δ : ℝ} (hη : 0 < η)
    (h : ∀ i, lm n σ (fun q => a q + η * e q i) - η * y i - η * δ + Real.log (2 * Fintype.card J) / n
        < lm n σ a ∧
      lm n σ (fun q => a q + -η * e q i) + η * y i - η * δ + Real.log (2 * Fintype.card J) / n
        < lm n σ a) : ∃ q ∈ A, ∀ i, |e q i - y i| < δ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q₀, hq₀⟩ := hA.exists
  have hJ : Nonempty J := ⟨(hcon q₀ hq₀).choose⟩
  have hJ0 : (0:ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  let up (i : J) (q : Q) : ℝ := (a q + η * e q i) + (-(η * y i) - η * δ)
  let dn (i : J) (q : Q) : ℝ := (a q + -η * e q i) + (η * y i - η * δ)
  have b1 (i) : Bdd (fun q => a q + η * e q i) := ha.add ((Bdd.const η).mul (he i))
  have b2 (i) : Bdd (fun q => a q + -η * e q i) := ha.add ((Bdd.const (-η)).mul (he i))
  have hu (i) : Bdd (up i) := (b1 i).add (Bdd.const _)
  have hd (i) : Bdd (dn i) := (b2 i).add (Bdd.const _)
  have pt (q : Q) (hq : q ∈ A) : Real.exp (n * a q) ≤ ∑ i, (Real.exp (n * up i q) + Real.exp (n * dn i q)) := by
    obtain ⟨i, hi⟩ := hcon q hq
    have : Real.exp (n * a q) ≤ Real.exp (n * up i q) + Real.exp (n * dn i q) := by
      rcases le_abs.mp hi with hi | hi
      · refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hn.le))
          (le_add_of_nonneg_right (Real.exp_pos _).le)
        simp only [up]; nlinarith
      · refine le_trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ hn.le))
          (le_add_of_nonneg_left (Real.exp_pos _).le)
        simp only [dn]; nlinarith
    exact this.trans (Finset.single_le_sum (f := fun i => Real.exp (n * up i q) + Real.exp (n * dn i q))
      (fun i _ => by positivity) (Finset.mem_univ i))
  have hi (i : J) : Integrable (fun q => Real.exp (n * up i q) + Real.exp (n * dn i q)) σ :=
    ((hu i).exp n).int.add ((hd i).exp n).int
  have hint : ∫ q, Real.exp (n * a q) ∂σ ≤ ∫ q, ∑ i, (Real.exp (n * up i q) + Real.exp (n * dn i q)) ∂σ :=
    integral_mono_ae (ha.exp n).int (integrable_finsetSum Finset.univ fun i _ => hi i) (hA.mono pt)
  rw [lm_exp hn ha, integral_finsetSum _ fun i _ => hi i] at hint
  have small {t : ℝ} (ht : t + Real.log (2 * Fintype.card J) / n < lm n σ a) :
      Real.exp (n * t) < Real.exp (n * lm n σ a) / (2 * Fintype.card J) := by
    rw [lt_div_iff₀ (by positivity)]
    rw [← Real.exp_log (show (0:ℝ) < 2 * Fintype.card J by positivity)]
    rw [← Real.exp_add]
    apply Real.exp_lt_exp.mpr
    have := mul_lt_mul_of_pos_left ht hn
    rwa [mul_add, mul_div_cancel₀ _ hn.ne'] at this
  have hlt : ∑ i : J, ∫ q, (Real.exp (n * up i q) + Real.exp (n * dn i q)) ∂σ <
      ∑ _i : J, Real.exp (n * lm n σ a) / Fintype.card J := by
    refine Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ => ?_
    rw [integral_add ((hu i).exp n).int ((hd i).exp n).int, lm_exp hn (hu i), lm_exp hn (hd i)]
    have s1 := small (t := lm n σ (up i)) (by
      simp only [up]; rw [lm_shift hn.le (b1 i)]; linarith [(h i).1])
    have s2 := small (t := lm n σ (dn i)) (by
      simp only [dn]; rw [lm_shift hn.le (b2 i)]; linarith [(h i).2])
    refine (add_lt_add s1 s2).trans_eq ?_
    field_simp; ring
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hJ0.ne'] at hlt
  exact absurd (hint.trans_lt hlt) (lt_irrefl _)
end

/-- Averages approach every vector that passes the maximum tests. -/
theorem approach {J : Type*} [Fintype J] {Q : ℕ → Type*} [∀ k, MeasurableSpace (Q k)]
    {σ : ∀ k, Measure (Q k)} [∀ k, IsProbabilityMeasure (σ k)] {n : ℕ → ℝ} (hn : Tendsto n atTop atTop)
    {e : ∀ k, Q k → J → ℝ} (he : ∀ k i, Bdd fun q => e k q i) {A : ∀ k, Set (Q k)}
    (hA : ∀ k, ∀ᵐ q ∂(σ k), q ∈ A k) {Λ : EuclideanSpace ℝ J → ℝ}
    (hL : ∀ h, Tendsto (fun k => lm (n k) (σ k) fun q => ∑ i, h i * e k q i) atTop (𝓝 (Λ h)))
    {C : ℝ} (hC : ∀ x k, Λ (x + k) + Λ (x - k) - 2 * Λ x ≤ C * ‖k‖ ^ 2) {y : J → ℝ}
    (hy : ∀ h : EuclideanSpace ℝ J, ‖h‖ = 1 → ∃ G, ∑ i, h i * y i ≤ G ∧
      Tendsto (fun t : ℝ => Λ (t • h) / t) atTop (𝓝 G)) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∃ q ∈ A k, ∀ i, |e k q i - y i| < δ := by
  classical
  have hsum (k) (h : EuclideanSpace ℝ J) : Bdd fun q => ∑ i, h i * e k q i := by
    have (s : Finset J) : Bdd fun q => ∑ i ∈ s, h i * e k q i := by
      induction s using Finset.induction_on with
      | empty => simpa using Bdd.const 0
      | insert i s hi ih => simp_rw [Finset.sum_insert hi]; exact ((Bdd.const _).mul (he k i)).add ih
    exact this _
  have hpos : ∀ᶠ k in atTop, 0 < n k := hn.eventually_gt_atTop 0
  have h0 : Λ 0 = 0 := by
    refine tendsto_nhds_unique (hL 0) ?_
    simp [lm_const]
  have hconv : ConvexOn ℝ univ Λ := by
    refine ⟨convex_univ, fun x _ z _ a b ha hb hab => ?_⟩
    refine le_of_tendsto_of_tendsto (hL (a • x + b • z)) (((hL x).const_mul a).add ((hL z).const_mul b)) ?_
    filter_upwards [hpos] with k hk
    refine le_trans (le_of_eq ?_) (lm_convex (σ := σ k) hk (hsum k x) (hsum k z) ha hb hab)
    congr 1; ext q
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨D, hD⟩ := convex_smooth hconv hC
  let Y : EuclideanSpace ℝ J →L[ℝ] ℝ := ∑ i, y i • EuclideanSpace.proj i
  have hY (h : EuclideanSpace ℝ J) : Y h = ∑ i, h i * y i := by
    simp [Y, mul_comm]
  have hmem := Pressure.test_vector (f := Λ) (D := D) Y hconv h0 (fun x => (hD x).1) fun x hx => by
    obtain ⟨G, h1, h2⟩ := hy x hx
    exact ⟨G, by rw [hY]; exact h1, h2⟩
  obtain ⟨_, ⟨h, rfl⟩, hh⟩ := Metric.mem_closure_iff.mp hmem (δ / 2) (half_pos hδ)
  let v (i : J) : EuclideanSpace ℝ J := EuclideanSpace.single i 1
  have hv (i) : ‖v i‖ = 1 := by simp [v]
  have hclose (i) : |D h (v i) - y i| < δ / 2 := by
    have e1 : D h (v i) - y i = (D h - Y) (v i) := by
      rw [sub_apply, hY]; simp [v]
    rw [e1, ← Real.norm_eq_abs]
    refine ((D h - Y).le_opNorm _).trans_lt ?_
    rw [hv, mul_one, ← dist_eq_norm, dist_comm]; exact hh
  -- a small step in each coordinate
  obtain ⟨η, hη, hηC⟩ : ∃ η : ℝ, 0 < η ∧ C * η ≤ δ / 8 := by
    refine ⟨δ / (8 * (|C| + 1)), by positivity, ?_⟩
    have : |C| * (δ / (8 * (|C| + 1))) ≤ δ / 8 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [abs_nonneg C]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)).trans this
  have hlog : Tendsto (fun k => Real.log (2 * Fintype.card J) / n k) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  have step (s : ℝ) (hs : |s| = η) (i : J) : ∀ᶠ k in atTop,
      lm (n k) (σ k) (fun q => ∑ j, h j * e k q j + s * e k q i) - s * D h (v i) - η * (δ / 2) +
        Real.log (2 * Fintype.card J) / n k < lm (n k) (σ k) (fun q => ∑ j, h j * e k q j) := by
    have t1 := hL (h + s • v i)
    have e1 (k) : (fun q => ∑ j, (h + s • v i) j * e k q j) = fun q => ∑ j, h j * e k q j + s * e k q i := by
      ext q
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib]
      congr 1
      simp [v]
    simp_rw [e1] at t1
    have t2 := ((t1.sub_const (s * D h (v i))).sub_const (η * (δ / 2))).add hlog
    refine t2.eventually_lt (hL h) ?_
    have a := (hD h).2 (s • v i)
    rw [map_smul, norm_smul, hv, mul_one, Real.norm_eq_abs, hs, smul_eq_mul] at a
    nlinarith
  filter_upwards [hpos, eventually_all.mpr (step η (abs_of_pos hη)),
    eventually_all.mpr (step (-η) (by rw [abs_neg, abs_of_pos hη]))] with k hk h1 h2
  obtain ⟨q, hqA, hq⟩ := finite_tilt (σ := σ k) hk (hsum k h) (he k) (hA k) (fun i => D h (v i)) (δ := δ / 2) hη
    fun i => ⟨h1 i, by have := h2 i; linarith⟩
  exact ⟨q, hqA, fun i => by
    have := abs_sub_le (e k q i) (D h (v i)) (y i)
    linarith [hq i, hclose i]⟩

end Projection.Law
#print axioms Projection.Law.convex_smooth
#print axioms Projection.Law.finite_tilt
#print axioms Projection.Law.approach
