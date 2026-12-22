import Bands.Control
import Mathlib.Analysis.LocallyConvex.Separation

/-! One displacement for all prices. Displacements can be mixed with the help of the seed, so the
attainable bounds form a convex set. A target outside this set is separated from it by a price. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix unitInterval ENNReal
namespace Band
open Access (Input inputs before Schedule)

variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

/-- Use the first bit of a split seed to choose between two functions. -/
def mix (τ : I → Bool × I) (F G : Input 1 J → ℝ) (p : Input 1 J) : ℝ :=
  if (τ p.1).1 = true then F ((τ p.1).2, p.2) else G ((τ p.1).2, p.2)

/-- A seed that contains an independent bit with success probability `θ`. -/
def Splits (τ : I → Bool × I) (θ : ℝ) : Prop :=
  Measurable τ ∧ (volume : Measure I).map τ =
    (ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false).prod
      (volume : Measure I)

lemma exists_split {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : ∃ τ, Splits τ θ := by
  set β : Measure Bool :=
    ENNReal.ofReal θ • Measure.dirac true + ENNReal.ofReal (1 - θ) • Measure.dirac false with hβ
  have : IsProbabilityMeasure β := by
    refine ⟨?_⟩
    simp only [hβ, Measure.add_apply, Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add h0 (by linarith)]
    simp
  obtain ⟨τ, h2, h3⟩ := Measure.exists_measurable_map_eq (β.prod (volume : Measure I))
  exact ⟨τ, h2, h3⟩

section mix
variable {τ : I → Bool × I} {θ : ℝ} {F G : Input 1 J → ℝ}

lemma mix_law (hτ : Splits τ θ) : (inputs J S).map (fun p => ((τ p.1).1, ((τ p.1).2, p.2))) =
    ENNReal.ofReal θ • (inputs J S).map (Prod.mk true) +
      ENNReal.ofReal (1 - θ) • (inputs J S).map (Prod.mk false) := by
  obtain ⟨h1, h2⟩ := hτ
  set Γ : Measure (Fin J → Fin 1 → ℝ) :=
    Measure.pi fun j : Fin J => Access.gauss (S (j + 1) - S j) with hΓ
  have e : (fun p : Input 1 J => ((τ p.1).1, ((τ p.1).2, p.2))) =
      MeasurableEquiv.prodAssoc ∘ Prod.map τ id := rfl
  rw [e, ← Measure.map_map (MeasurableEquiv.measurable _) (h1.prodMap measurable_id), inputs,
    ← hΓ, ← Measure.map_prod_map _ _ h1 measurable_id, h2, Measure.map_id, Measure.prodAssoc_prod,
    Measure.add_prod, Measure.prod_smul_left, Measure.prod_smul_left, Measure.dirac_prod,
    Measure.dirac_prod]

lemma mix_integral (hτ : Splits τ θ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hFm : Measurable F)
    (hGm : Measurable G) (hF : Integrable F (inputs J S)) (hG : Integrable G (inputs J S)) :
    Integrable (mix τ F G) (inputs J S) ∧ ∫ p, mix τ F G p ∂(inputs J S) =
      θ * ∫ p, F p ∂(inputs J S) + (1 - θ) * ∫ p, G p ∂(inputs J S) := by
  let H : Bool × Input 1 J → ℝ := fun z => if z.1 = true then F z.2 else G z.2
  have hH : Measurable H := Measurable.ite (measurable_fst (measurableSet_singleton true))
    (hFm.comp measurable_snd) (hGm.comp measurable_snd)
  have hs := hτ.1
  have hm : Measurable fun p : Input 1 J => ((τ p.1).1, ((τ p.1).2, p.2)) := by fun_prop
  have t1 : Measurable (Prod.mk true : Input 1 J → Bool × Input 1 J) := measurable_prodMk_left
  have t2 : Measurable (Prod.mk false : Input 1 J → Bool × Input 1 J) := measurable_prodMk_left
  have i1 : Integrable H ((inputs J S).map (Prod.mk true)) := by
    rw [integrable_map_measure hH.aestronglyMeasurable t1.aemeasurable]
    exact hF.congr (Eventually.of_forall fun p => by simp [H])
  have i2 : Integrable H ((inputs J S).map (Prod.mk false)) := by
    rw [integrable_map_measure hH.aestronglyMeasurable t2.aemeasurable]
    exact hG.congr (Eventually.of_forall fun p => by simp [H])
  have i3 : Integrable H ((inputs J S).map fun p => ((τ p.1).1, ((τ p.1).2, p.2))) := by
    rw [mix_law hτ]
    exact (i1.smul_measure ENNReal.ofReal_ne_top).add_measure
      (i2.smul_measure ENNReal.ofReal_ne_top)
  constructor
  · exact (integrable_map_measure hH.aestronglyMeasurable hm.aemeasurable).1 i3
  · have e : ∫ p, mix τ F G p ∂(inputs J S) =
        ∫ z, H z ∂((inputs J S).map fun p => ((τ p.1).1, ((τ p.1).2, p.2))) :=
      (integral_map hm.aemeasurable hH.aestronglyMeasurable).symm
    rw [e, mix_law hτ, integral_add_measure (i1.smul_measure ENNReal.ofReal_ne_top)
      (i2.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
      integral_map t1.aemeasurable hH.aestronglyMeasurable,
      integral_map t2.aemeasurable hH.aestronglyMeasurable,
      ENNReal.toReal_ofReal h0, ENNReal.toReal_ofReal (by linarith)]
    simp [H]

lemma mix_before (hτ : Measurable τ) {j : ℕ} (hF : Measurable[before 1 J j] F)
    (hG : Measurable[before 1 J j] G) : Measurable[before 1 J j] (mix τ F G) := by
  let φ : Input 1 J → I × ({i : Fin J // i.1 < j} → Fin 1 → ℝ) := fun p => (p.1, fun i => p.2 i)
  have hφ : Measurable[before 1 J j] φ := comap_measurable φ
  have h1 : Measurable[before 1 J j] fun p : Input 1 J => (τ p.1).1 :=
    (measurable_fst.comp (hτ.comp (measurable_fst (α := I)
      (β := {i : Fin J // i.1 < j} → Fin 1 → ℝ)))).comp hφ
  have h2 : @Measurable _ _ (before 1 J j) (before 1 J j)
      fun p : Input 1 J => (((τ p.1).2, p.2) : Input 1 J) := by
    refine measurable_comap_iff.2 ?_
    have h3 : Measurable fun q : I × ({i : Fin J // i.1 < j} → Fin 1 → ℝ) =>
        ((τ q.1).2, q.2) := by fun_prop
    exact h3.comp hφ
  exact Measurable.ite (h1 (measurableSet_singleton true)) (hF.comp h2) (hG.comp h2)

lemma mix_memLp (hτ : Splits τ θ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (hFm : Measurable F)
    (hGm : Measurable G) (hF : MemLp F 2 (inputs J S)) (hG : MemLp G 2 (inputs J S)) :
    MemLp (mix τ F G) 2 (inputs J S) := by
  have hm : Measurable (mix τ F G) := by
    have hs := hτ.1
    have h2 : Measurable fun p : Input 1 J => (((τ p.1).2, p.2) : Input 1 J) := by fun_prop
    have h3 : Measurable fun p : Input 1 J => (τ p.1).1 := by fun_prop
    exact Measurable.ite (h3 (measurableSet_singleton true)) (hFm.comp h2) (hGm.comp h2)
  rw [memLp_two_iff_integrable_sq hm.aestronglyMeasurable]
  refine (mix_integral hτ h0 h1 (hFm.pow_const 2) (hGm.pow_const 2) hF.integrable_sq
    hG.integrable_sq).1.congr (Eventually.of_forall fun p => ?_)
  by_cases h : (τ p.1).1 = true <;> simp [mix, h]

end mix

/-- A displacement out of the band, known after `n` steps. -/
structure Leaves (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (a : ℝ) (n : ℕ) (Y : Input 1 J → ℝ) :
    Prop where
  meas : Measurable[before 1 J n] Y
  sq : MemLp Y 2 (inputs J S)
  out : ∀ p, a ≤ |walk n p + Y p|

/-- Bounds on the second moment and on the errors of prediction before the first steps. -/
def bounds (J : ℕ) (S : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (a : ℝ) (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {x | ∃ Y : Input 1 J → ℝ, Leaves S a n Y ∧ ∫ p, Y p ^ 2 ∂(inputs J S) ≤ x 0 ∧
    ∀ j : Fin n, ∃ G : Input 1 J → ℝ, Measurable[before 1 J j] G ∧ MemLp G 2 (inputs J S) ∧
      ∫ p, (Y p - G p) ^ 2 ∂(inputs J S) ≤ x j.succ}

lemma bounds_upper {a : ℝ} {n : ℕ} {x y : Fin (n + 1) → ℝ} (hx : x ∈ bounds J S a n)
    (h : ∀ i, x i ≤ y i) : y ∈ bounds J S a n := by
  obtain ⟨Y, h1, h2, h3⟩ := hx
  refine ⟨Y, h1, h2.trans (h 0), fun j => ?_⟩
  obtain ⟨G, g1, g2, g3⟩ := h3 j
  exact ⟨G, g1, g2, g3.trans (h _)⟩

/-- Mixing with the seed. -/
lemma bounds_convex (a : ℝ) (n : ℕ) : Convex ℝ (bounds J S a n) := by
  rintro x ⟨Y, h1, h2, h3⟩ y ⟨Z, k1, k2, k3⟩ θ η hθ hη hs
  obtain rfl : η = 1 - θ := by linarith
  have hθ1 : θ ≤ 1 := by linarith
  obtain ⟨τ, hτ⟩ := exists_split hθ hθ1
  have hle := Access.before_le 1 J
  have m1 := h1.meas.mono (hle n) le_rfl
  have m2 := k1.meas.mono (hle n) le_rfl
  refine ⟨mix τ Y Z, ⟨mix_before hτ.1 h1.meas k1.meas, mix_memLp hτ hθ hθ1 m1 m2 h1.sq k1.sq,
    fun p => ?_⟩, ?_, fun j => ?_⟩
  · have e : ∀ s, walk n p = walk n ((s, p.2) : Input 1 J) := fun s => rfl
    unfold mix
    split_ifs
    · rw [e (τ p.1).2]; exact h1.out _
    · rw [e (τ p.1).2]; exact k1.out _
  · have h4 := (mix_integral (S := S) hτ hθ hθ1 (m1.pow_const 2) (m2.pow_const 2)
      h1.sq.integrable_sq k1.sq.integrable_sq).2
    have e : ∀ p, mix τ Y Z p ^ 2 = mix τ (fun p => Y p ^ 2) (fun p => Z p ^ 2) p := fun p => by
      unfold mix; split_ifs <;> rfl
    simp_rw [e]
    rw [h4]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left h2 hθ) (mul_le_mul_of_nonneg_left k2 hη)
  · obtain ⟨G, g1, g2, g3⟩ := h3 j
    obtain ⟨H, l1, l2, l3⟩ := k3 j
    have n1 := g1.mono (hle j) le_rfl
    have n2 := l1.mono (hle j) le_rfl
    refine ⟨mix τ G H, mix_before hτ.1 g1 l1, mix_memLp hτ hθ hθ1 n1 n2 g2 l2, ?_⟩
    have h4 := (mix_integral (S := S) hτ hθ hθ1 ((m1.sub n1).pow_const 2) ((m2.sub n2).pow_const 2)
      (h1.sq.sub g2).integrable_sq (k1.sq.sub l2).integrable_sq).2
    have e : ∀ p, (mix τ Y Z p - mix τ G H p) ^ 2 =
        mix τ (fun p => (Y - G) p ^ 2) (fun p => (Z - H) p ^ 2) p := fun p => by
      unfold mix; split_ifs <;> rfl
    simp_rw [e]
    rw [h4]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left g3 hθ) (mul_le_mul_of_nonneg_left l3 hη)

/-! ### Prices from weights -/

/-- The price at each time is the sum of the weights so far. -/
def priceOf {n : ℕ} (w : Fin (n + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (j + 1), if h : i < n + 1 then w ⟨i, h⟩ else 0

lemma weigh {n : ℕ} (w : Fin (n + 1) → ℝ) (A : ℝ) (e : ℕ → ℝ) :
    w 0 * A + ∑ j : Fin n, w j.succ * (A - e j) = priceOf w n * A - ∑ j ∈ Finset.range n,
      (priceOf w (j + 1) - priceOf w j) * e j := by
  have h1 : ∀ j : Fin n, priceOf w (j + 1) - priceOf w j = w j.succ := fun j => by
    rw [priceOf, Finset.sum_range_succ, ← priceOf, add_sub_cancel_left, dif_pos (by omega)]; rfl
  rw [Finset.sum_range fun j => (priceOf w (j + 1) - priceOf w j) * e j]
  simp_rw [h1, mul_sub]
  rw [Finset.sum_sub_distrib, ← add_sub_assoc, ← Finset.sum_mul, ← add_mul, ← Fin.sum_univ_succ]
  congr 2
  rw [priceOf, Finset.sum_range fun i => if h : i < n + 1 then w ⟨i, h⟩ else 0]
  exact Finset.sum_congr rfl fun i _ => by rw [dif_pos i.2]

lemma parts (P e : ℕ → ℝ) (n : ℕ) :
    P 0 * e 0 + ∑ j ∈ Finset.range n, P (j + 1) * (e (j + 1) - e j) =
      P n * e n - ∑ j ∈ Finset.range n, (P (j + 1) - P j) * e j := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ← add_assoc, ih]; ring

lemma grid_sum (P : ℕ → ℝ) (n : ℕ) (N : ℝ) : ∑ j ∈ Finset.range n, (P (j + 1) - P j) * (j / N) =
    P n * (n / N) - 1 / N * ∑ j ∈ Finset.range n, P (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, ih]; push_cast; ring

/-- The least mean square cost of leaving the band. -/
def least (a : ℝ) : ℝ := peak (1 / a ^ 2)

/-- **One displacement for all prices.** -/
theorem common_control (hS : Schedule J S) {n : ℕ} (hn : n + 1 ≤ J)
    (hgrid : ∀ j ≤ n, S (j + 1) 0 0 - S j 0 0 = 1 / ((n : ℝ) + 1)) {a : ℝ} (ha : 0 < a) {e : ℝ}
    (he : 0 < e) :
    (fun i : Fin (n + 1 + 1) => least a * (1 - ((i.1 - 1 : ℕ) : ℝ) / ((n : ℝ) + 1)) + e) ∈
      bounds J S a (n + 1) := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  set t : Fin (n + 1 + 1) → ℝ := fun i => least a * (1 - ((i.1 - 1 : ℕ) : ℝ) / N) with ht
  by_contra hc
  -- separation
  let U : Set (Fin (n + 1 + 1) → ℝ) := Set.univ.pi fun i => Iio (t i + e)
  have hU : IsOpen U := isOpen_set_pi finite_univ fun i _ => isOpen_Iio
  have hUc : Convex ℝ U := convex_pi fun i _ => convex_Iio _
  have hdis : Disjoint U (bounds J S a (n + 1)) := by
    refine Set.disjoint_left.2 fun x hx hx' => hc (bounds_upper hx' fun i => ?_)
    exact (hx i (mem_univ i)).le
  obtain ⟨f, c, f1, f2⟩ := geometric_hahn_banach_open hUc hU (bounds_convex a (n + 1)) hdis
  set w : Fin (n + 1 + 1) → ℝ := fun i => f (Pi.single i 1) with hw
  have hf : ∀ x, f x = ∑ i, w i * x i := by
    intro x
    conv_lhs => rw [← Finset.univ_sum_single x]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : (Pi.single i (x i) : Fin (n + 1 + 1) → ℝ) = x i • Pi.single i 1 := by
      rw [← Pi.single_smul]; simp
    rw [this, map_smul, smul_eq_mul, mul_comm]
  have htU : t ∈ U := fun i _ => by simp only [mem_Iio]; linarith
  have hft := f1 t htU
  -- weights are nonnegative
  have hw0 : ∀ i, 0 ≤ w i := by
    intro i
    by_contra hneg
    have hneg := not_le.1 hneg
    set s := (c - f t) / (-w i) with hs
    have hs0 : 0 < s := div_pos (by linarith) (by linarith)
    have h1 : t - s • Pi.single i 1 ∈ U := fun k _ => by
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mem_Iio]
      have : 0 ≤ s * (Pi.single i 1 : Fin (n + 1 + 1) → ℝ) k :=
        mul_nonneg hs0.le (by by_cases h : k = i <;> simp [h])
      linarith
    have h2 := f1 _ h1
    rw [map_sub, map_smul, smul_eq_mul] at h2
    have h3 : s * f (Pi.single i 1) = -(c - f t) := by
      change s * w i = _
      have hwi : w i ≠ 0 := hneg.ne
      rw [hs]; field_simp
    rw [h3] at h2; linarith
  -- the total of the target
  have htot : f t = least a * (1 / N * ∑ j ∈ Finset.range (n + 1), priceOf w (j + 1)) := by
    have h1 := weigh w (1 : ℝ) fun j => (j : ℝ) / N
    rw [grid_sum] at h1
    rw [hf, Fin.sum_univ_succ]
    have e1 : ∀ j : Fin (n + 1), w j.succ * t j.succ =
        least a * (w j.succ * (1 - (j : ℝ) / N)) := fun j => by simp only [ht]; simp; ring
    have e2 : w 0 * t 0 = least a * (w 0 * 1) := by simp only [ht]; simp; ring
    simp_rw [e1]
    rw [e2, ← Finset.mul_sum, ← mul_add, h1]
    have e3 : ((n + 1 : ℕ) : ℝ) / N = 1 := by push_cast; exact div_self hN0.ne'
    rw [e3]; ring
  -- a cheap displacement for the perturbed price
  have hkey : ∀ η > 0, c ≤ f t + least a * η + a ^ 2 * η := by
    intro η hη
    set P : ℕ → ℝ := fun j => priceOf w j + η with hP
    have hp0 : ∀ i, 0 ≤ (if h : i < n + 1 + 1 then w ⟨i, h⟩ else 0) := fun i => by
      split_ifs
      · exact hw0 _
      · exact le_rfl
    have hPpos : ∀ j, 0 < P j := fun j =>
      add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun i _ => hp0 i) hη
    have hPmono : ∀ j, P j ≤ P (j + 1) := fun j => by
      simp only [hP]
      have : priceOf w (j + 1) = priceOf w j + _ := Finset.sum_range_succ _ _
      rw [this]
      linarith [hp0 (j + 1)]
    obtain ⟨Y, y1, ⟨K, y2⟩, y3, y4⟩ := price_control hS hn hgrid ha (P := P)
      (fun j _ => hPpos j) (fun j _ => hPmono j) hη
    have hle := Access.before_le 1 J
    have y5 : MemLp Y 2 (inputs J S) := bounded_memLp (y1.mono (hle _) le_rfl) y2
    set D : Input 1 J → Fin 1 → ℝ := fun p _ => Y p with hD
    have hDm : MemLp D 2 (inputs J S) :=
      MemLp.of_bound (measurable_pi_iff.2 fun _ => y1.mono (hle _) le_rfl).aestronglyMeasurable
        (max K 0) (Eventually.of_forall fun p =>
          (pi_norm_le_iff_of_nonneg (le_max_right _ _)).2 fun _ => (y2 p).trans (le_max_left _ _))
    set E := explained J S D with hE
    have hlast : pred J S D (n + 1) = Y :=
      condExp_of_stronglyMeasurable (hle _) y1.stronglyMeasurable
        ((coord_memLp hDm).integrable (by norm_num))
    have hEn : E (n + 1) = ∫ p, Y p ^ 2 ∂(inputs J S) := by rw [hE, explained, hlast]
    have hEn0 : 0 ≤ E (n + 1) := integral_nonneg fun _ => sq_nonneg _
    have hres : ∀ j, ∫ p, (Y p - pred J S D j p) ^ 2 ∂(inputs J S) = E (n + 1) - E j := by
      intro j
      have m2 := pred_memLp hDm j
      have i1 : Integrable (fun p => Y p ^ 2) (inputs J S) := y5.integrable_sq
      have i2 : Integrable (fun p => 2 * (pred J S D j p * Y p)) (inputs J S) :=
        (m2.integrable_mul y5).const_mul 2
      have i3 : Integrable (fun p => pred J S D j p ^ 2) (inputs J S) := m2.integrable_sq
      have i4 : Integrable (fun p => Y p ^ 2 - 2 * (pred J S D j p * Y p)) (inputs J S) :=
        i1.sub i2
      have k1 : ∫ p, pred J S D j p * Y p ∂(inputs J S) = E j := by
        have := pull_pred hDm le_rfl m2 (pred_meas j)
        rw [← this]
        exact integral_congr_ae (Eventually.of_forall fun p => (sq _).symm)
      have k2 : ∀ p, (Y p - pred J S D j p) ^ 2 =
          Y p ^ 2 - 2 * (pred J S D j p * Y p) + pred J S D j p ^ 2 := fun p => by ring
      simp_rw [k2]
      rw [integral_add i4 i3, integral_sub i1 i2, integral_const_mul, k1, hEn]
      have k3 : ∫ p, pred J S D j p ^ 2 ∂(inputs J S) = E j := rfl
      rw [k3]; ring
    let x : Fin (n + 1 + 1) → ℝ := Fin.cons (E (n + 1)) fun j => E (n + 1) - E j
    have hx : x ∈ bounds J S a (n + 1) := by
      refine ⟨Y, ⟨y1, y5, y3⟩, by simp [x, hEn], fun j => ⟨pred J S D j, (pred_meas _).measurable,
        pred_memLp hDm _, ?_⟩⟩
      rw [hres]; simp [x]
    have h1 := f2 x hx
    have h2 : f x = priceOf w (n + 1) * E (n + 1) - ∑ j ∈ Finset.range (n + 1),
        (priceOf w (j + 1) - priceOf w j) * E j := by
      rw [← weigh, hf, Fin.sum_univ_succ]; simp [x]
    rw [parts, ← hN] at y4
    have h3 : f x ≤ P (n + 1) * E (n + 1) -
        ∑ j ∈ Finset.range (n + 1), (P (j + 1) - P j) * E j := by
      rw [h2]
      have e1 : ∀ j, P (j + 1) - P j = priceOf w (j + 1) - priceOf w j := fun j => by
        simp only [hP]; ring
      simp_rw [e1]
      have : priceOf w (n + 1) * E (n + 1) ≤ P (n + 1) * E (n + 1) :=
        mul_le_mul_of_nonneg_right (by simp only [hP]; linarith) hEn0
      linarith
    have ht0 : 0 < 1 / a ^ 2 / N := by positivity
    have h4 := answer_le_peak (T := 1 / a ^ 2) (stages_steps ht0 (n := n + 1) (P := P)
      (fun j _ => hPpos j) (fun j _ => hPmono j) le_rfl) (by simp [stages])
      (by rw [stages_span]; push_cast; rw [← hN]; field_simp) 0
    rw [stages_budget] at h4
    have h5 : a ^ 2 * (peak (1 / a ^ 2) * (1 / a ^ 2 / N *
        ∑ j ∈ Finset.range (n + 1), P (j + 1))) = f t + least a * η := by
      rw [htot]
      simp only [hP]
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, least]
      push_cast
      rw [← hN]
      field_simp
    have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg a)
    rw [h5] at h6
    linarith
  have hlim : Tendsto (fun η : ℝ => f t + least a * η + a ^ 2 * η) (𝓝[>] 0) (𝓝 (f t)) := by
    have : Continuous fun η : ℝ => f t + least a * η + a ^ 2 * η := by fun_prop
    have h := this.tendsto 0
    simp only [mul_zero, add_zero] at h
    exact h.mono_left nhdsWithin_le_nhds
  have := ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono fun η hη => hkey η hη)
  linarith

end Band
