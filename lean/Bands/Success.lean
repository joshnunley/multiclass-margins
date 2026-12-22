import Bands.Energy
import Bands.Attained
import Bands.SearchLimit

/-! Success below the capacity for procedures with matrix products, and the capacity. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- Push a number out of the band `(-a, a)`. -/
def clear (a x : ℝ) : ℝ := if a ≤ |x| then x else if 0 ≤ x then a else -a

lemma measurable_clear (a : ℝ) : Measurable (clear a) :=
  Measurable.ite (measurableSet_le measurable_const measurable_norm) measurable_id
    (Measurable.ite measurableSet_Ici measurable_const measurable_const)

lemma clear_out (a x : ℝ) : a ≤ |clear a x| := by
  unfold clear
  split_ifs with h1 h2
  · exact h1
  · exact le_abs_self a
  · rw [abs_neg]; exact le_abs_self a

lemma clear_sq (a x : ℝ) : (x - clear a x) ^ 2 = inside a x := by
  unfold clear inside
  split_ifs with h1 h2
  · rw [max_eq_right (by linarith)]; ring
  · rw [abs_of_nonneg h2] at h1 ⊢
    rw [max_eq_left (by linarith)]; ring
  · rw [abs_of_neg (not_le.1 h2)] at h1 ⊢
    rw [max_eq_left (by linarith)]; ring

/-- The targets for the correction. -/
def targets (a : ℝ) {n : ℕ} (M : Mat n 1) : Mat n 1 := fun i j => clear a (M i j)

lemma measurable_targets (a : ℝ) (n : ℕ) : Measurable (targets a : Mat n 1 → Mat n 1) :=
  measurable_matrix fun i j => (measurable_clear a).comp (measurable_entry measurable_id i j)

lemma targets_close {a ε : ℝ} (hε : 0 < ε) {n : ℕ} (hn : 0 < n) {ν : Measure (Fin 1 → ℝ)}
    (hν : ∀ᵐ x ∂ν, a ≤ |x 0|) {M : Mat n 1} (hM : W2 (rowLaw M) ν < ENNReal.ofReal ε) :
    ‖M - targets a M‖ ≤ ε * √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [W2_symm] at hM
  have h1 := inside_small hε hν hM
  have hc : Continuous fun x : Fin 1 → ℝ => inside a (x 0) :=
    (inside_cont a).comp (continuous_apply 0)
  rw [rowLaw, integral_map (measurable_of_countable _).aemeasurable hc.aestronglyMeasurable,
    integral_unif, inv_mul_le_iff₀ hn'] at h1
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [norm_sq, mul_pow, Real.sq_sqrt hn'.le, mul_comm]
  refine (le_of_eq ?_).trans h1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [targets, clear_sq]

/-- **Success below the capacity.** Procedures with `O(log n)` products by a single vector return
a direction with all projections outside the band, with probability tending to one. -/
theorem products_succeed {a u : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hu : peak (1 / a ^ 2) < u ^ 2)
    {n d : ℕ → ℕ} (h : Growing n d u) (hd : ∀ k, 0 < d k) :
    ∃ (K : ℝ) (m : ℕ → ℕ) (P : ∀ k, Procedure Unit (n k) (d k) 1 1), 0 < K ∧
      (∀ k, (m k : ℝ) ≤ K * (Real.log (n k) + 1)) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ¬ Clears a (X * (P k).output (m k) () X)}) atTop (𝓝 0) := by
  have h1 : √(peak (1 / a ^ 2)) < u := (Real.sqrt_lt' hu0).2 hu
  set s := (√(peak (1 / a ^ 2)) + u) / 2 with hs
  have hs0 : 0 < s := by have := Real.sqrt_nonneg (peak (1 / a ^ 2)); positivity
  have hsu : s < u := by linarith
  have hbs : least a ≤ s ^ 2 := by
    rw [least]
    exact (Real.sqrt_le_left hs0.le).1 (by linarith)
  set θ := (u - s) / (1 + s) with hθ
  have hθ0 : 0 < θ := div_pos (by linarith) (by linarith)
  have hθu : θ + (1 + θ) * s = u := by
    have : (1 + s) ≠ 0 := by linarith
    rw [hθ]; field_simp; ring
  obtain ⟨ν, hν, hout⟩ := attained ha hu0 hθ0.le hs0 hbs hθu
  set a' := (1 + θ) * a with ha'
  have ha'0 : 0 < a' := by positivity
  obtain ⟨K, m, P, hK, hm, hP⟩ := rows_attained hu0 h (fun k => hd k) hν
    (T := fun k => targets a') (fun k => measurable_targets a' (n k))
    (fun δ hδ => ⟨δ, hδ, Eventually.of_forall fun k M hM => targets_close hδ (h.pos k) hout hM⟩)
    (show 0 < θ * a / 2 by positivity) one_pos
  refine ⟨K, m, P, hK, hm, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP
    (fun _ => bot_le) fun k => measure_mono fun X hX => ?_⟩
  rintro ⟨M, -, hM⟩
  refine hX fun i => ?_
  have h2 := hM i
  have h3 : |(X * (P k).output (m k) () X) i 0 - targets a' M i 0| ≤ θ * a := by
    have h4 : ‖row (X * (P k).output (m k) () X - targets a' M) i‖ =
        |(X * (P k).output (m k) () X) i 0 - targets a' M i 0| := by
      rw [row, EuclideanSpace.norm_eq]
      simp [Real.sqrt_sq_eq_abs]
    rw [← h4]; linarith
  have h5 : a' ≤ |targets a' M i 0| := clear_out a' _
  have h6 := abs_sub_abs_le_abs_sub (targets a' M i 0) ((X * (P k).output (m k) () X) i 0)
  rw [abs_sub_comm] at h6
  have h7 : a' = a + θ * a := by rw [ha']; ring
  linarith

/-- **The price formula.** The region contains a law outside the band exactly when `u²` is at least
the height of the recursion, the supremum over prices of the optimal cost. -/
theorem price_formula {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    (∃ ν ∈ region 1 u, ∀ᵐ x ∂ν, a ≤ |x 0|) ↔ peak (1 / a ^ 2) ≤ u ^ 2 := by
  constructor
  · rintro ⟨ν, hν, h⟩
    by_contra hc
    obtain ⟨ε, hε, h1⟩ := region_far ha (not_le.1 hc)
    obtain ⟨ν', h2, h3⟩ := hν.2 (ENNReal.ofReal ε) (ENNReal.ofReal_pos.2 hε)
    have h4 := h1 ν hν.1 h
    have h5 : distW2 ν (region 1 u) ≤ W2 ν ν :=
      iInf₂_le_of_le ν hν le_rfl
    have h6 : W2 ν ν = 0 := W2_self ν
    rw [h6] at h5
    exact absurd (h4.trans h5) (not_le.2 (ENNReal.ofReal_pos.2 hε))
  · intro h
    obtain ⟨ν, h1, h2⟩ := attained (θ := 0) (s := u) ha hu le_rfl hu h (by ring)
    exact ⟨ν, h1, by simpa using h2⟩

/-- A number `c` separates the aspect ratios `n / d` at which some procedures with a total of `o(d)`
matrix product columns clear the band from those at which all of them fail. -/
def IsProductCapacity (a c : ℝ) : Prop :=
  ∀ α : ℝ, 0 < α → ∀ n d : ℕ → ℕ, (∀ k, 0 < n k ∧ 0 < d k) → Proportional atTop n d α →
    (α < c → ∃ (m : ℕ → ℕ) (P : ∀ k, Procedure Unit (n k) (d k) 1 1),
      Tendsto (fun k => ((m k : ℝ) + 1) * 2 / d k) atTop (𝓝 0) ∧
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | Clears a (X * (P k).output (m k) () X)}) atTop (𝓝 1)) ∧
    (c < α → ∀ m w : ℕ → ℕ, Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0) →
      ∀ (Ω : ℕ → Type) [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k))
        [∀ k, IsProbabilityMeasure (μ k)] (P : ∀ k, Procedure (Ω k) (n k) (d k) (w k) 1),
      Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k))))
        {x | Clears a (x.2 * (P k).output (m k) x.1 x.2)}) atTop (𝓝 0))

lemma Proportional.growing {n d : ℕ → ℕ} {α : ℝ} (hα : 0 < α) (hp : ∀ k, 0 < n k ∧ 0 < d k)
    (h : Proportional atTop n d α) : Growing n d √(1 / α) := by
  refine ⟨fun k => (hp k).1, h.large, ?_⟩
  have h1 := (h.ratio.inv₀ hα.ne').sqrt
  rw [← one_div] at h1
  exact h1.congr fun k => by rw [inv_div]

lemma measurable_clears {n d w : ℕ} (a : ℝ) (m : ℕ) (P : Procedure Unit n d w 1) :
    MeasurableSet {X : Mat n d | Clears a (X * P.output m () X)} := by
  have h : Measurable fun X : Mat n d => X * P.output m () X :=
    measurable_mmul measurable_id (P.measurable_output m measurable_const measurable_id)
  have e : {X : Mat n d | Clears a (X * P.output m () X)} =
      ⋂ i, {X | a ≤ |(X * P.output m () X) i 0|} := by
    ext X; simp [Clears]
  rw [e]
  exact MeasurableSet.iInter fun i =>
    measurableSet_le measurable_const (measurable_norm.comp (measurable_entry h i 0))

/-- The height is positive. -/
lemma peak_pos {T : ℝ} (hT : 0 < T) : 0 < peak T := by
  refine lt_of_lt_of_le ?_ (le_peak (constant_price hT) 0)
  have hf : Profile (base (1 / T) 1) := base_profile (by positivity) zero_le_one
  change 0 < ∫ y, base (1 / T) 1 (0 + y) ∂gauss T
  rw [integral_gauss hT]
  simp only [zero_add]
  have hc : Continuous fun y => dens T y * base (1 / T) 1 y :=
    (show Continuous (dens T) by unfold dens; fun_prop).mul hf.cont
  have hd : ∀ y, 0 < dens T y := fun y => by unfold dens; positivity
  have h0 : ∀ y, 0 ≤ dens T y * base (1 / T) 1 y := fun y =>
    mul_nonneg (hd y).le (by unfold base; positivity)
  have hi : Integrable fun y => dens T y * base (1 / T) 1 y := by
    refine (dens_int hT).mul_bdd (c := base (1 / T) 1 0) hf.cont.aestronglyMeasurable
      (Eventually.of_forall fun y => hf.bound y)
  rw [integral_pos_iff_support_of_nonneg h0 hi]
  refine IsOpen.measure_pos _ hc.isOpen_support ⟨0, ?_⟩
  refine (mul_pos (hd 0) ?_).ne'
  simp only [base, abs_zero, sub_zero, max_eq_left zero_le_one, one_pow, mul_one]
  positivity

/-- **Capacity for matrix products.** It is the reciprocal of the height of the recursion. -/
theorem product_capacity {a : ℝ} (ha : 0 < a) :
    IsProductCapacity a (1 / peak (1 / a ^ 2)) := by
  have hpos : 0 < peak (1 / a ^ 2) := peak_pos (by positivity)
  intro α hα n d hp h
  have hg := Proportional.growing hα hp h
  have hu0 : 0 < √(1 / α) := Real.sqrt_pos.2 (by positivity)
  have hu2 : √(1 / α) ^ 2 = 1 / α := Real.sq_sqrt (by positivity)
  refine ⟨fun hlt => ?_, fun hlt m w hw Ω _ μ _ P => ?_⟩
  · have h1 : peak (1 / a ^ 2) < √(1 / α) ^ 2 := by
      rw [hu2, lt_one_div hpos hα]; exact hlt
    obtain ⟨K, m, P, hK, hm, hP⟩ := products_succeed ha hu0 h1 hg fun k => (hp k).2
    refine ⟨m, P, ?_, ?_⟩
    · -- logarithmically many products
      have hdr : Tendsto (fun k => (d k : ℝ)) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp h.large
      have h2 : Tendsto (fun k => Real.log (d k) / d k) atTop (𝓝 0) :=
        Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hdr
      have h3 : Tendsto (fun k => (1 : ℝ) / d k) atTop (𝓝 0) := by
        simp only [one_div]; exact hdr.inv_tendsto_atTop
      have h4 := ((h2.const_mul (2 * K)).add
        (h3.const_mul (2 * (K * (Real.log (α + 1) + 1) + 1))))
      rw [mul_zero, mul_zero, add_zero] at h4
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4
        (Eventually.of_forall fun k => by positivity) ?_
      filter_upwards [h.ratio.eventually (ge_mem_nhds (show α < α + 1 by linarith))] with k hk
      have hdk : (0 : ℝ) < d k := by exact_mod_cast (hp k).2
      have hnk : (0 : ℝ) < n k := by exact_mod_cast (hp k).1
      have h5 : Real.log (n k) ≤ Real.log (α + 1) + Real.log (d k) := by
        rw [← Real.log_mul (by linarith) hdk.ne']
        exact Real.log_le_log hnk ((div_le_iff₀ hdk).1 hk)
      have h6 : (m k : ℝ) ≤ K * (Real.log (α + 1) + Real.log (d k) + 1) :=
        (hm k).trans (mul_le_mul_of_nonneg_left (by linarith) hK.le)
      rw [show 2 * K * (Real.log (d k) / d k) + 2 * (K * (Real.log (α + 1) + 1) + 1) * (1 / d k) =
        (2 * K * Real.log (d k) + 2 * (K * (Real.log (α + 1) + 1) + 1)) / d k by ring]
      refine div_le_div_of_nonneg_right ?_ hdk.le
      linarith
    · have h2 : ∀ k, gmat (Fin (n k)) (Fin (d k)) {X | Clears a (X * (P k).output (m k) () X)} =
          1 - gmat (Fin (n k)) (Fin (d k)) {X | ¬ Clears a (X * (P k).output (m k) () X)} := by
        intro k
        have h3 := prob_compl_eq_one_sub (μ := gmat (Fin (n k)) (Fin (d k)))
          (measurable_clears a (m k) (P k)).compl
        rw [compl_compl] at h3
        exact h3
      simp_rw [h2]
      have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop (α := ℕ)))
        hP (Or.inl ENNReal.one_ne_top)
      rwa [tsub_zero] at h3
  · refine products_fail ha ?_ hg hw μ P
    rw [hu2, one_div_lt hα hpos]; exact hlt

end Band
