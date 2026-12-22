import Bands.Pursue
import Bands.Necessity

/-! Second moments of laws near the region, and uniform integrability of one law. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section moments
variable {r : ℕ}

lemma dot_self (v : Fin r → ℝ) : 0 ≤ v ⬝ᵥ v :=
  dot_nonneg' v

/-- Quadratic quantities pass between laws at small distance. -/
lemma transfer {F : (Fin r → ℝ) → ℝ} (hF : Measurable F) (h0 : ∀ x, 0 ≤ F x)
    (h : ∀ x y, F x ≤ 2 * F y + 2 * ((x - y) ⬝ᵥ (x - y))) {ε : ℝ} (hε : 0 < ε)
    {μ ν : Measure (Fin r → ℝ)} (hW : W2 μ ν < ENNReal.ofReal ε) :
    ∫⁻ x, ENNReal.ofReal (F x) ∂μ ≤
      2 * ∫⁻ x, ENNReal.ofReal (F x) ∂ν + ENNReal.ofReal (2 * ε ^ 2) := by
  have h1 : (⨅ γ ∈ {γ : Measure ((Fin r → ℝ) × (Fin r → ℝ)) |
      γ.map Prod.fst = μ ∧ γ.map Prod.snd = ν},
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ∂γ) < ENNReal.ofReal (ε ^ 2) := by
    by_contra hc
    refine absurd hW (not_lt.2 ?_)
    have e : ENNReal.ofReal ε = (ENNReal.ofReal (ε ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ε) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hε.le]
    rw [e, W2]
    exact ENNReal.rpow_le_rpow (not_lt.1 hc) (by norm_num)
  simp only [iInf_lt_iff] at h1
  obtain ⟨γ, ⟨g1, g2⟩, g3⟩ := h1
  have m0 : Measurable fun x => ENNReal.ofReal (F x) := hF.ennreal_ofReal
  have m1 : Measurable fun p : (Fin r → ℝ) × (Fin r → ℝ) => ENNReal.ofReal (F p.2) :=
    m0.comp measurable_snd
  rw [← g1, ← g2, lintegral_map m0 measurable_fst, lintegral_map m0 measurable_snd]
  calc ∫⁻ p, ENNReal.ofReal (F p.1) ∂γ ≤ ∫⁻ p, (2 * ENNReal.ofReal (F p.2) +
        2 * ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2))) ∂γ := by
        refine lintegral_mono fun p => ?_
        refine (ENNReal.ofReal_le_ofReal (h p.1 p.2)).trans (le_of_eq ?_)
        rw [ENNReal.ofReal_add (by linarith [h0 p.2]) (by linarith [dot_self (p.1 - p.2)]),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
        norm_num
    _ = 2 * ∫⁻ p, ENNReal.ofReal (F p.2) ∂γ +
        2 * ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ∂γ := by
        rw [lintegral_add_left (m1.const_mul 2), lintegral_const_mul 2 m1,
          lintegral_const_mul' 2 _ (by norm_num)]
    _ ≤ _ := by
        refine add_le_add le_rfl ((mul_le_mul_right g3.le 2).trans (le_of_eq ?_))
        rw [ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- The squared length beyond radius `R`. -/
def beyond (R : ℝ) (x : Fin r → ℝ) : ℝ := max (√(x ⬝ᵥ x) - R) 0 ^ 2

lemma measurable_beyond (R : ℝ) : Measurable (beyond R : (Fin r → ℝ) → ℝ) := by
  unfold beyond dotProduct; fun_prop

lemma beyond_nonneg (R : ℝ) (x : Fin r → ℝ) : 0 ≤ beyond R x := sq_nonneg _

lemma len_eq (x : Fin r → ℝ) : √(x ⬝ᵥ x) = ‖WithLp.toLp 2 x‖ := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  simp [dotProduct, sq]

lemma beyond_le (R : ℝ) (x y : Fin r → ℝ) :
    beyond R x ≤ 2 * beyond R y + 2 * ((x - y) ⬝ᵥ (x - y)) := by
  have h1 : √(x ⬝ᵥ x) ≤ √(y ⬝ᵥ y) + √((x - y) ⬝ᵥ (x - y)) := by
    rw [len_eq, len_eq, len_eq, WithLp.toLp_sub]
    have := norm_add_le (WithLp.toLp 2 y) (WithLp.toLp 2 x - WithLp.toLp 2 y)
    rwa [add_sub_cancel] at this
  have h2 := Real.sq_sqrt (dot_self (x - y))
  set s := √((x - y) ⬝ᵥ (x - y)) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have h3 : max (√(x ⬝ᵥ x) - R) 0 ≤ max (√(y ⬝ᵥ y) - R) 0 + s :=
    max_le (by linarith [le_max_left (√(y ⬝ᵥ y) - R) 0])
      (add_nonneg (le_max_right _ _) hs0)
  rw [← h2, beyond, beyond]
  set p := max (√(y ⬝ᵥ y) - R) 0
  calc _ ≤ (p + s) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h3 2
    _ ≤ _ := by nlinarith [sq_nonneg (p - s)]

lemma dot_le_beyond (R : ℝ) (x : Fin r → ℝ) :
    x ⬝ᵥ x ≤ 2 * R ^ 2 + 2 * beyond R x := by
  have h1 := Real.sq_sqrt (dot_self x)
  rw [beyond]
  have h2 : √(x ⬝ᵥ x) ≤ R + max (√(x ⬝ᵥ x) - R) 0 := by
    linarith [le_max_left (√(x ⬝ᵥ x) - R) 0]
  set p := max (√(x ⬝ᵥ x) - R) 0 with hp
  have hp0 : 0 ≤ p := le_max_right _ _
  calc x ⬝ᵥ x = √(x ⬝ᵥ x) ^ 2 := h1.symm
    _ ≤ (R + p) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ ≤ _ := by nlinarith [sq_nonneg (R - p)]

lemma measurable_len : Measurable fun x : Fin r → ℝ => x ⬝ᵥ x := by unfold dotProduct; fun_prop

/-- Laws in the region have finite second moments. -/
lemma region_moment {u : ℝ} {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) :
    ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞ := by
  obtain ⟨ν', h1, h2⟩ := hν.2 (ENNReal.ofReal 1) (by simp)
  have h3 := transfer measurable_len dot_self (fun x y => by
    have h4 : x = y + (x - y) := by abel
    have h5 : ∀ v w : Fin r → ℝ, (v + w) ⬝ᵥ (v + w) ≤ 2 * (v ⬝ᵥ v) + 2 * (w ⬝ᵥ w) := by
      intro v w
      simp only [dotProduct, Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_le_sum fun i _ => by nlinarith [sq_nonneg (v i - w i)]
    calc x ⬝ᵥ x = (y + (x - y)) ⬝ᵥ (y + (x - y)) := by rw [← h4]
      _ ≤ _ := h5 _ _) one_pos h2
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by norm_num) ?_,
    ENNReal.ofReal_ne_top⟩) h3
  obtain ⟨J, S, D, hS, hD, rfl⟩ := h1
  have hm : Measurable fun p : Input r J => ∑ j, p.2 j + u • D p := by
    have := hD.meas; fun_prop
  rw [outputLaw, lintegral_map measurable_len.ennreal_ofReal hm]
  have hL : MemLp (fun p : Input r J => ∑ j, p.2 j + u • D p) 2 (inputs J S) := by
    refine MemLp.add ?_ (hD.sq.const_smul u)
    refine memLp_finsetSum _ fun j _ => ?_
    exact (gauss_memLp (S (j + 1) - S j)).comp_measurePreserving
      ((measurePreserving_eval (fun j : Fin J => Access.gauss (S (j + 1) - S j)) j).comp
        measurePreserving_snd)
  have hi : Integrable (fun p : Input r J => (∑ j, p.2 j + u • D p) ⬝ᵥ (∑ j, p.2 j + u • D p))
      (inputs J S) := by
    unfold dotProduct
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((memLp_pi_iff.1 hL) i).integrable_mul ((memLp_pi_iff.1 hL) i)
  exact hi.lintegral_lt_top.ne

/-- Uniform integrability of one law. -/
lemma exists_radius {ν : Measure (Fin r → ℝ)} (hν : ∫⁻ x, ENNReal.ofReal (x ⬝ᵥ x) ∂ν ≠ ∞)
    {c : ℝ} (hc : 0 < c) : ∃ R : ℝ, 0 ≤ R ∧
      ∫⁻ x, ENNReal.ofReal (beyond R x) ∂ν ≤ ENNReal.ofReal c := by
  have h1 : Tendsto (fun k : ℕ => ∫⁻ x, ENNReal.ofReal (beyond (k : ℝ) x) ∂ν) atTop
      (𝓝 (∫⁻ _, 0 ∂ν)) := by
    refine tendsto_lintegral_of_dominated_convergence (fun x => ENNReal.ofReal (x ⬝ᵥ x))
      (fun k => (measurable_beyond _).ennreal_ofReal) (fun k => Eventually.of_forall fun x => ?_)
      hν (Eventually.of_forall fun x => ?_)
    · refine ENNReal.ofReal_le_ofReal ?_
      have h2 : max (√(x ⬝ᵥ x) - (k : ℝ)) 0 ≤ √(x ⬝ᵥ x) :=
        max_le (by linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (Real.sqrt_nonneg _)
      calc beyond (k : ℝ) x ≤ √(x ⬝ᵥ x) ^ 2 := pow_le_pow_left₀ (le_max_right _ _) h2 2
        _ = _ := Real.sq_sqrt (dot_self x)
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ⌈√(x ⬝ᵥ x)⌉₊] with k hk
      have h2 : √(x ⬝ᵥ x) ≤ k := Nat.ceil_le.1 hk
      rw [beyond, max_eq_right (by linarith)]
      simp
  rw [lintegral_zero] at h1
  obtain ⟨k, hk⟩ := (h1.eventually (ge_mem_nhds (ENNReal.ofReal_pos.2 hc))).exists
  exact ⟨k, Nat.cast_nonneg k, hk⟩

end moments

end Band
