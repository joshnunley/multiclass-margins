import Bands.MassLimit

/-! The largest height at a long horizon. The largest value of the answer at zero is asymptotic to
the limiting total integral divided by the square root of `2 π T`. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace Band

variable {S T : ℝ} {L : List (ℝ × ℝ)} {f g : ℝ → ℝ}

/-- The largest answer at horizon `T`. -/
def peak (T : ℝ) : ℝ := sSup {v | ∃ L, IsPrice T L ∧ v = answer L 0}

/-- After a further time, the height is at most the total integral times the Gaussian height. -/
lemma answer_le_mass (h : IsPrice T L) (hS : 0 < S) (hST : S < T) (x : ℝ) :
    answer L x ≤ horizonMass S * (√(2 * Real.pi * (T - S)))⁻¹ := by
  obtain ⟨M, N, p, h1, -, -, h3, h5, -, -, -, h4⟩ := h.cut hS hST
  have hf := answer_profile h1
  rw [h4]
  refine (evolve_le_heat h3 hf x).trans ?_
  rw [h5]
  refine (heat_le hf (by linarith) x).trans ?_
  exact mul_le_mul_of_nonneg_right (mass_le_horizon h1) (by positivity)

lemma peak_bdd (hT : 0 < T) : BddAbove {v | ∃ L, IsPrice T L ∧ v = answer L 0} := by
  refine ⟨horizonMass (T / 2) * (√(2 * Real.pi * (T - T / 2)))⁻¹, ?_⟩
  rintro _ ⟨L, h, rfl⟩
  exact answer_le_mass h (by linarith) (by linarith) 0

lemma le_peak (h : IsPrice T L) (x : ℝ) : answer L x ≤ peak T :=
  ((answer_profile h).le_zero x).trans (le_csSup (peak_bdd h.pos) ⟨L, h, rfl⟩)

lemma peak_le (hS : 0 < S) (hST : S < T) :
    peak T ≤ horizonMass S * (√(2 * Real.pi * (T - S)))⁻¹ := by
  refine csSup_le ⟨_, _, constant_price (hS.trans hST), rfl⟩ ?_
  rintro _ ⟨L, h, rfl⟩
  exact answer_le_mass h hS hST 0

/-- The heat evolution of a profile is spread out near zero. -/
lemma heat_ge {t a K C x : ℝ} (hf : Profile f) (ht : 0 < t) (hK : 0 < K)
    (h : Integrable fun x => x ^ 2 * f x) (hC : ∫ x, x ^ 2 * f x ≤ C) (hx : |x| ≤ a) :
    dens t (a + K) * (mass f - C / K ^ 2) ≤ heat t f x := by
  have ha : 0 ≤ a := (abs_nonneg x).trans hx
  have hm : MeasurableSet {x : ℝ | K < |x|} := measurableSet_lt (by fun_prop) (by fun_prop)
  have h1 := tail_le hf hK h hC
  have h2 : mass f - C / K ^ 2 ≤ ∫ u in {x : ℝ | K < |x|}ᶜ, f u := by
    have := integral_add_compl hm hf.int
    rw [mass]; linarith
  refine (mul_le_mul_of_nonneg_left h2 (dens_nonneg _ _)).trans ?_
  rw [← integral_const_mul, heat_dens ht]
  refine le_trans ?_ (setIntegral_le_integral (s := {x : ℝ | K < |x|}ᶜ) (hf.dens_mul ht x)
    (Eventually.of_forall fun u => mul_nonneg (dens_nonneg _ _) (hf.nonneg u)))
  refine setIntegral_mono_on (hf.int.const_mul _).integrableOn (hf.dens_mul ht x).integrableOn
    hm.compl fun u hu => mul_le_mul_of_nonneg_right (dens_anti ht ?_) (hf.nonneg u)
  have h3 : |u| ≤ K := not_lt.1 hu
  rw [abs_of_nonneg (add_nonneg ha hK.le)]
  linarith [abs_sub u x]

lemma dens_flat {t a K : ℝ} (ht : 0 < t) (ha : 0 ≤ a) (hK : 0 ≤ K) :
    2 * a * dens t (a + K) ≤ 1 := by
  rw [← dens_total ht]
  refine le_trans ?_ (setIntegral_le_integral (s := Icc (-a) a) (dens_int ht)
    (Eventually.of_forall (dens_nonneg t)))
  have h1 : ∫ _ in Icc (-a) a, dens t (a + K) = 2 * a * dens t (a + K) := by
    rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by linarith)]
    ring
  rw [← h1]
  refine setIntegral_mono_on (integrableOn_const (by simp)) (dens_int ht).integrableOn
    measurableSet_Icc fun x hx => dens_anti ht ?_
  rw [abs_of_nonneg (add_nonneg ha hK)]
  exact (abs_le.2 hx).trans (by linarith)

/-- Mass near zero at the horizon bounds the height from below. -/
theorem peak_ge {a K : ℝ} (hS : 1 ≤ S) (hST : S < T) (ha : 0 < a) (hK : 0 < K) :
    horizonMass T ≤ 2 * a * peak T +
      2 * a * dens (T - S) (a + K) * ((32 + 8 * (S - 1)) / K ^ 2) +
      (1 - 2 * a * dens (T - S) (a + K)) * horizonMass S := by
  have hS0 : 0 < S := by linarith
  have ht : 0 < T - S := by linarith
  refine csSup_le (masses_nonempty (hS0.trans hST)) ?_
  rintro _ ⟨L, h, rfl⟩
  obtain ⟨M, N, p, h1, -, -, h3, h5, -, -, -, h4⟩ := h.cut hS0 hST
  have hf := answer_profile h1
  have hg := answer_profile h
  obtain ⟨m1, m2⟩ := second_moment h1 hS
  set C := 32 + 8 * (S - 1)
  set A := dens (T - S) (a + K)
  have hv : volume.real (Icc (-a) a) = 2 * a := by
    rw [measureReal_def, Real.volume_Icc, ENNReal.toReal_ofReal (by linarith)]; ring
  have hle : ∀ x, answer L x ≤ heat (T - S) (answer M) x := fun x => by
    rw [h4, ← h5]; exact evolve_le_heat h3 hf x
  have hh := hf.heat ht.le
  have e1 : 2 * a * (A * (mass (answer M) - C / K ^ 2)) ≤
      ∫ x in Icc (-a) a, heat (T - S) (answer M) x := by
    rw [← hv, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on (integrableOn_const (by simp)) hh.int.integrableOn measurableSet_Icc
      fun x hx => heat_ge hf ht hK m1 m2 (abs_le.2 hx)
  have e2 : ∫ x in Icc (-a) a, answer L x ≤ 2 * a * peak T := by
    rw [← hv, ← smul_eq_mul, ← setIntegral_const]
    exact setIntegral_mono_on hg.int.integrableOn (integrableOn_const (by simp)) measurableSet_Icc
      fun x _ => le_peak h x
  have e3 : (∫ x in Icc (-a) a, heat (T - S) (answer M) x) - ∫ x in Icc (-a) a, answer L x ≤
      mass (answer M) - mass (answer L) := by
    rw [← heat_mass hf (T - S), mass, mass, ← integral_sub hh.int.integrableOn hg.int.integrableOn,
      ← integral_sub hh.int hg.int]
    exact setIntegral_le_integral (hh.int.sub hg.int)
      (Eventually.of_forall fun x => sub_nonneg.2 (hle x))
  have e4 := mul_le_mul_of_nonneg_left (mass_le_horizon h1)
    (sub_nonneg.2 (dens_flat (a := a) (K := K) ht ha.le hK.le))
  linarith

/-- The scaled Gaussian density at a fixed multiple of the square root of the time. -/
lemma dens_scaled (b K : ℝ) (S : ℝ) : Tendsto (fun T => √T * dens (T - S) (b * √T + K)) atTop
    (𝓝 (dens 1 b)) := by
  have h1 : Tendsto (fun T : ℝ => K / √T) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
  have h2 : Tendsto (fun T : ℝ => 1 - S / T) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
  have h3 : Tendsto (fun T : ℝ => (√(2 * Real.pi * (1 - S / T)))⁻¹ *
      Real.exp (-(b + K / √T) ^ 2 / (2 * (1 - S / T)))) atTop
      (𝓝 ((√(2 * Real.pi * (1 - 0)))⁻¹ * Real.exp (-(b + 0) ^ 2 / (2 * (1 - 0))))) := by
    refine Tendsto.mul ?_ ?_
    · exact ((Real.continuous_sqrt.tendsto _).comp (h2.const_mul _)).inv₀ (by rw [sub_zero, mul_one]; positivity)
    · refine (Real.continuous_exp.tendsto _).comp ?_
      exact (((h1.const_add b).pow 2).neg).div (h2.const_mul 2) (by norm_num)
  have e : dens 1 b = (√(2 * Real.pi * (1 - 0)))⁻¹ * Real.exp (-(b + 0) ^ 2 / (2 * (1 - 0))) := by
    simp [dens]
  rw [e]
  refine h3.congr' ?_
  filter_upwards [eventually_gt_atTop (max S 0)] with T hT
  have hT0 : 0 < T := (le_max_right _ _).trans_lt hT
  have hTS : 0 < T - S := sub_pos.2 ((le_max_left _ _).trans_lt hT)
  have hs : 0 < √T := Real.sqrt_pos.2 hT0
  have h4 : 1 - S / T = (T - S) / T := by field_simp
  have h5 : √T ^ 2 = T := Real.sq_sqrt hT0.le
  rw [dens, h4, ← mul_assoc]
  congr 1
  · rw [← mul_div_assoc, Real.sqrt_div' _ hT0.le, inv_div, div_eq_mul_inv]
  · congr 1
    have h6 : b + K / √T = (b * √T + K) / √T := by field_simp
    rw [h6, div_pow, h5]
    field_simp

/-- **Height at a long horizon.** -/
theorem peak_tendsto :
    Tendsto (fun T => √T * peak T) atTop (𝓝 (limitMass / √(2 * Real.pi))) := by
  have hpi : 0 < √(2 * Real.pi) := by positivity
  refine tendsto_order.2 ⟨fun u hu => ?_, fun u hu => ?_⟩
  · -- lower bound
    have c1 : Tendsto (fun b => dens 1 b * limitMass) (𝓝[>] 0) (𝓝 (dens 1 0 * limitMass)) :=
      (((dens_cont 1).tendsto 0).mono_left nhdsWithin_le_nhds).mul_const _
    have e1 : dens 1 0 * limitMass = limitMass / √(2 * Real.pi) := by
      simp [dens, div_eq_inv_mul]
    rw [e1] at c1
    obtain ⟨b, hb, hb0⟩ := ((c1.eventually_const_lt hu).and self_mem_nhdsWithin).exists
    have hb0 : 0 < b := hb0
    have c2 : Tendsto (fun S => dens 1 b * limitMass - (horizonMass S - limitMass) / (2 * b)) atTop
        (𝓝 (dens 1 b * limitMass - (limitMass - limitMass) / (2 * b))) :=
      tendsto_const_nhds.sub ((horizonMass_tendsto.sub_const _).div_const _)
    rw [sub_self, zero_div, sub_zero] at c2
    obtain ⟨S, hS, hS1⟩ := ((c2.eventually_const_lt hb).and (eventually_ge_atTop 1)).exists
    have c3 : Tendsto (fun K : ℝ => dens 1 b * (limitMass - (32 + 8 * (S - 1)) / K ^ 2) -
        (horizonMass S - limitMass) / (2 * b)) atTop
        (𝓝 (dens 1 b * (limitMass - 0) - (horizonMass S - limitMass) / (2 * b))) :=
      ((tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop two_ne_zero))).const_mul _).sub_const _
    rw [sub_zero] at c3
    obtain ⟨K, hK, hK0⟩ := ((c3.eventually_const_lt hS).and (eventually_gt_atTop 0)).exists
    have c4 := ((dens_scaled b K S).mul_const
      (limitMass - (32 + 8 * (S - 1)) / K ^ 2)).sub_const ((horizonMass S - limitMass) / (2 * b))
    filter_upwards [c4.eventually_const_lt hK, eventually_gt_atTop S] with T h1 hT
    have hT0 : 0 < T := by linarith
    have hs : 0 < √T := Real.sqrt_pos.2 hT0
    refine h1.trans_le ?_
    have h2 := peak_ge hS1 hT (mul_pos hb0 hs) hK0
    have h3 := limitMass_le hT0
    have h4 := limitMass_le (one_pos.trans_le hS1)
    have h5 : 0 ≤ 2 * (b * √T) * dens (T - S) (b * √T + K) * (horizonMass S - limitMass) :=
      mul_nonneg (mul_nonneg (by positivity) (dens_nonneg _ _)) (sub_nonneg.2 h4)
    rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ (by positivity)]
    nlinarith
  · -- upper bound
    have h0 : limitMass < u * √(2 * Real.pi) := (div_lt_iff₀ hpi).1 hu
    obtain ⟨S, hS, hS1⟩ :=
      ((horizonMass_tendsto.eventually_lt_const h0).and (eventually_ge_atTop 1)).exists
    have hS0 : 0 < S := by linarith
    have c := (dens_scaled 0 0 S).const_mul (horizonMass S)
    have e : horizonMass S * dens 1 0 < u := by
      simp only [dens, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, neg_zero, zero_div,
        Real.exp_zero, mul_one]
      rwa [← div_eq_mul_inv, div_lt_iff₀ hpi]
    filter_upwards [c.eventually_lt_const e, eventually_gt_atTop S] with T h1 hT
    refine lt_of_le_of_lt ?_ h1
    have h2 := mul_le_mul_of_nonneg_left (peak_le hS0 hT) (Real.sqrt_nonneg T)
    refine h2.trans (le_of_eq ?_)
    simp [dens]
    ring

end Band
