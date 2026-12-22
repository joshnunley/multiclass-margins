import Mathlib.Probability.ProductMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
/-! The renewal equation of a process with exponential waiting times, and the first step of an
independent sequence. The weight in the equation is only measurable. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Cascade.Renewal

theorem primitive_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {C : NNReal}
    (hf : ∀ a b : ℝ, IntervalIntegrable f volume a b) (hb : ∀ y, ‖f y‖ ≤ C) (c : ℝ) :
    LipschitzWith C fun s => ∫ y in c..s, f y := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [dist_eq_norm, intervalIntegral.integral_interval_sub_left (hf c x) (hf c y), Real.dist_eq]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun z _ => hb z

theorem bounded_integrable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {C : ℝ}
    (hf : AEStronglyMeasurable f volume) (hb : ∀ y, ‖f y‖ ≤ C) (a b : ℝ) : IntervalIntegrable f volume a b := by
  rw [intervalIntegrable_iff]
  exact Measure.integrableOn_of_bounded (M := C) (by simp) hf (Eventually.of_forall hb)

/-- The bounded solution of the renewal equation is explicit. -/
theorem solve {h φ : ℝ → ℂ} {T t : ℝ} (hm : Measurable h) (hb : ∀ y, ‖h y‖ ≤ 1) (pm : Measurable φ)
    (pb : ∀ y, ‖φ y‖ ≤ 1) (p1 : φ T = 1) (ht : t ≤ T)
    (eq : ∀ s, φ s = Complex.exp s * ∫ y in Ioi s, Complex.exp (-(y:ℂ)) * (h y * φ y)) :
    φ t = Complex.exp (∫ y in t..T, (h y - 1)) := by
  set g : ℝ → ℂ := fun y => Complex.exp (-(y:ℂ)) * (h y * φ y) with hg
  have ne (y : ℝ) : ‖Complex.exp (-(y:ℂ))‖ = Real.exp (-y) := by
    rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal]
  have gm : Measurable g := by
    have : Measurable fun y : ℝ => Complex.exp (-(y:ℂ)) := by fun_prop
    exact this.mul (hm.mul pm)
  have gb (y : ℝ) : ‖g y‖ ≤ Real.exp (-y) := by
    rw [hg]; simp only [norm_mul, ne]
    have := mul_le_one₀ (hb y) (norm_nonneg _) (pb y)
    nlinarith [Real.exp_pos (-y)]
  have gi (s : ℝ) : IntegrableOn g (Ioi s) := by
    have h0 : IntegrableOn (fun y : ℝ => Real.exp (-y)) (Ioi s) := by simpa using exp_neg_integrableOn_Ioi s one_pos
    exact Integrable.mono' h0 gm.aestronglyMeasurable (Eventually.of_forall gb)
  set G : ℝ → ℂ := fun y => (Ici t).indicator g y with hG
  have Gm : Measurable G := gm.indicator measurableSet_Ici
  have Gb (y : ℝ) : ‖G y‖ ≤ (Real.toNNReal (Real.exp (-t)) : NNReal) := by
    rw [Real.coe_toNNReal _ (Real.exp_pos _).le, hG]
    by_cases hy : y ∈ Ici t
    · simp only [indicator_of_mem hy]
      exact (gb y).trans (Real.exp_le_exp.mpr (neg_le_neg hy))
    · simp only [indicator_of_notMem hy, norm_zero]; exact (Real.exp_pos _).le
  have Gi := bounded_integrable Gm.aestronglyMeasurable Gb
  have hi := bounded_integrable hm.aestronglyMeasurable hb
  set v : ℝ → ℂ := fun s => ∫ y in Ioi s, g y with hv
  have φv (s : ℝ) : Complex.exp (-(s:ℂ)) * φ s = v s := by
    rw [eq s, ← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
  have split (s : ℝ) (hs : t ≤ s) : v s = v t - ∫ y in t..s, G y := by
    have h1 : ∫ y in t..s, G y = ∫ y in Ioc t s, g y := by
      rw [intervalIntegral.integral_of_le hs]
      exact setIntegral_congr_fun measurableSet_Ioc fun y hy => indicator_of_mem (s := Ici t) hy.1.le g
    rw [h1, eq_sub_iff_add_eq, hv]
    simp only
    rw [← Ioc_union_Ioi_eq_Ioi hs, add_comm]
    refine (setIntegral_union ?_ measurableSet_Ioi ((gi t).mono_set Ioc_subset_Ioi_self) (gi s)).symm
    exact disjoint_left.mpr fun y h1 h2 => not_lt.mpr h1.2 h2
  set J : ℝ → ℂ := fun s => ∫ y in t..s, h y with hJ
  set F : ℝ → ℂ := (fun s => Complex.exp (J s)) • fun s => v t - ∫ y in t..s, G y with hF
  have JL : LipschitzWith 1 J := primitive_lipschitz hi (fun y => by simpa using hb y) t
  have ac : AbsolutelyContinuousOnInterval F t T := by
    refine AbsolutelyContinuousOnInterval.smul ?_ ?_
    · have hK : IsCompact (J '' uIcc t T) := isCompact_uIcc.image JL.continuous
      obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
      obtain ⟨K, hK'⟩ := (Complex.contDiff_exp (𝕜 := ℝ) (n := 1)).contDiffOn.exists_lipschitzOnWith one_ne_zero
        (convex_closedBall (0:ℂ) R) (isCompact_closedBall _ _)
      refine LipschitzOnWith.absolutelyContinuousOnInterval (K := K * 1) ?_
      exact (hK'.mono Subset.rfl).comp JL.lipschitzOnWith fun x hx => hR (mem_image_of_mem J hx)
    · have := (primitive_lipschitz Gi Gb t).lipschitzOnWith (s := uIcc t T)
      exact ((LipschitzWith.const (v t)).lipschitzOnWith.sub this).absolutelyContinuousOnInterval
  have d0 : ∀ᵐ x, x ∈ uIcc t T → HasDerivAt F 0 x := by
    filter_upwards [(hi t T).ae_hasDerivAt_integral, (Gi t T).ae_hasDerivAt_integral] with x h1 h2 hx
    have a1 := (h1 hx t left_mem_uIcc).cexp
    have a2 := (h2 hx t left_mem_uIcc).const_sub (v t)
    have a3 := a1.mul a2
    have hx' : t ≤ x := by rw [uIcc_of_le ht] at hx; exact hx.1
    refine a3.congr_deriv ?_
    have e : G x = g x := indicator_of_mem (s := Ici t) hx' g
    rw [← split x hx', ← φv x, e, hg]
    ring
  obtain ⟨C, hC⟩ := ac.const_of_ae_hasDerivAt_zero d0
  have e1 : F t = v t := by simp [hF, hJ]
  have e2 : F T = Complex.exp (J T) * v T := by
    rw [split T ht]; rfl
  have e3 : v t = Complex.exp (J T) * v T := by
    rw [← e1, ← e2, hC t left_mem_uIcc, hC T right_mem_uIcc]
  have e4 : φ t = Complex.exp t * v t := by
    rw [← φv t, ← mul_assoc, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, one_mul]
  rw [e4, e3, ← φv T, p1, mul_one, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [intervalIntegral.integral_sub (hi t T) (by simp), intervalIntegral.integral_const]
  simp only [hJ, Complex.real_smul, mul_one, Complex.ofReal_sub]
  ring

variable {E : Type*} [MeasurableSpace E]

/-- Put one point in front of a sequence. -/
def cons (z : E) (w : ℕ → E) : ℕ → E
  | 0 => z
  | n + 1 => w n

theorem cons_meas : Measurable fun p : E × (ℕ → E) => cons p.1 p.2 := by
  refine measurable_pi_lambda _ fun n => ?_
  cases n with
  | zero => exact measurable_fst
  | succ n => exact (measurable_pi_apply n).comp measurable_snd

theorem cons_mp (K : Measure E) [IsProbabilityMeasure K] :
    MeasurePreserving (fun p : E × (ℕ → E) => cons p.1 p.2)
      (K.prod (Measure.infinitePi fun _ : ℕ => K)) (Measure.infinitePi fun _ : ℕ => K) := by
  classical
  refine ⟨cons_meas, Measure.eq_infinitePi _ fun s t ht => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, s ⊆ Finset.range (N + 1) := by
    obtain ⟨N, hN⟩ := s.exists_nat_subset_range
    exact ⟨N, hN.trans (Finset.range_mono N.le_succ)⟩
  set u : ℕ → Set E := fun i => if i ∈ s then t i else univ with hu
  have um (i : ℕ) : MeasurableSet (u i) := by
    simp only [hu]; split_ifs
    · exact ht i
    · exact MeasurableSet.univ
  have e1 : Set.pi (s : Set ℕ) t = Set.pi (Finset.range (N + 1) : Set ℕ) u := by
    ext w
    simp only [Set.mem_pi, Finset.mem_coe, hu]
    refine ⟨fun h i _ => ?_, fun h i hi => ?_⟩
    · split_ifs with h'
      · exact h i h'
      · trivial
    · have := h i (hN hi); rwa [if_pos hi] at this
  have e2 : ∏ i ∈ s, K (t i) = ∏ i ∈ Finset.range (N + 1), K (u i) := by
    rw [← Finset.prod_subset hN fun i _ hi => by simp [hu, hi]]
    exact Finset.prod_congr rfl fun i hi => by simp [hu, hi]
  have e3 : (fun p : E × (ℕ → E) => cons p.1 p.2) ⁻¹' Set.pi (Finset.range (N + 1) : Set ℕ) u =
      u 0 ×ˢ Set.pi (Finset.range N : Set ℕ) fun i => u (i + 1) := by
    ext ⟨z, w⟩
    simp only [mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_range, mem_prod]
    refine ⟨fun h => ⟨h 0 (Nat.succ_pos _), fun i hi => h (i + 1) (Nat.succ_lt_succ hi)⟩, fun h i hi => ?_⟩
    cases i with
    | zero => exact h.1
    | succ i => exact h.2 i (Nat.lt_of_succ_lt_succ hi)
  rw [e1, e2, Measure.map_apply cons_meas (MeasurableSet.pi (Finset.countable_toSet _) fun i _ => um i), e3,
    Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => um _), Finset.prod_range_succ', mul_comm]
end Projection.Cascade.Renewal
#print axioms Projection.Cascade.Renewal.solve
#print axioms Projection.Cascade.Renewal.cons_mp
