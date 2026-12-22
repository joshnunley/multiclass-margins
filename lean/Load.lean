import Soften
import Rank
import Soft
/-! **Theorem 2, the unrestricted threshold.** The number of observations per dimension times the
probability of a violation is at most `log a + log log a` plus a constant. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

theorem phi_anti {a x : ℝ} (ha : 0 ≤ a) (h : a ≤ x) : phi x ≤ phi a := by
  rw [phi_eq, phi_eq]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  nlinarith

/-- The mass lost to one violated score. -/
def bite (M a x : ℝ) : ℝ := (Ioi a).indicator (fun x => 1 - Real.exp (-(M * min 1 ((x - a) ^ 2 / 4)))) x

theorem bite_meas (M a : ℝ) : Measurable (bite M a) := Measurable.indicator (by fun_prop) measurableSet_Ioi

theorem bite_mem {M : ℝ} (hM : 0 ≤ M) (a x : ℝ) : 0 ≤ bite M a x ∧ bite M a x ≤ (Ioi a).indicator (fun _ => 1) x := by
  have h : 0 ≤ M * min 1 ((x - a) ^ 2 / 4) := mul_nonneg hM (le_min zero_le_one (by positivity))
  by_cases hx : x ∈ Ioi a
  · simp only [bite, indicator_of_mem hx]
    exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)), by linarith [Real.exp_pos (-(M * min 1 ((x - a) ^ 2 / 4)))]⟩
  · simp [bite, indicator_of_notMem hx]

theorem bite_int {M : ℝ} (hM : 0 ≤ M) (a : ℝ) {A : Type*} [MeasurableSpace A] {ν : Measure A} [IsProbabilityMeasure ν] {f : A → ℝ} (hf : Measurable f) :
    Integrable (fun x => bite M a (f x)) ν := by
  refine Integrable.mono' (integrable_const (1:ℝ)) ((bite_meas M a).comp hf).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (bite_mem hM a _).1]
  refine (bite_mem hM a _).2.trans (indicator_le_self' (fun _ _ => zero_le_one) _)

theorem bite_mean {M a : ℝ} (hM : 0 < M) (ha : 0 ≤ a) :
    tail a - (phi a * Real.sqrt (Real.pi / M) + Real.exp (-M) * tail a) ≤ ∫ x, bite M a x ∂(gaussianReal 0 1) := by
  let g : ℝ → ℝ := fun x => Real.exp (-(M * min 1 ((x - a) ^ 2 / 4)))
  let k : ℝ → ℝ := fun x => Real.exp (-(M / 4) * (x - a) ^ 2)
  have hgm : Measurable g := by fun_prop
  have hkm : Measurable k := by fun_prop
  have hkc (x : ℝ) : k x ≤ 1 := Real.exp_le_one_iff.mpr (by have := sq_nonneg (x - a); nlinarith)
  have hgc (x : ℝ) : g x ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hM.le (le_min zero_le_one (by positivity))))
  have ig : Integrable g ((gaussianReal 0 1).restrict (Ioi a)) := Integrable.mono' (integrable_const (1:ℝ)) hgm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hgc x)
  have ik : Integrable k ((gaussianReal 0 1).restrict (Ioi a)) := Integrable.mono' (integrable_const (1:ℝ)) hkm.aestronglyMeasurable
    (Eventually.of_forall fun x => by rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact hkc x)
  have h1 : ∫ x, bite M a x ∂(gaussianReal 0 1) = tail a - ∫ x in Ioi a, g x ∂(gaussianReal 0 1) := by
    have : ∫ x, bite M a x ∂(gaussianReal 0 1) = ∫ x in Ioi a, (1 - g x) ∂(gaussianReal 0 1) := integral_indicator measurableSet_Ioi
    rw [this, integral_sub (integrable_const _) ig]
    simp [tail, Measure.real]
  have h2 : ∫ x in Ioi a, g x ∂(gaussianReal 0 1) ≤ ∫ x in Ioi a, (k x + Real.exp (-M)) ∂(gaussianReal 0 1) := by
    refine integral_mono ig (ik.add (integrable_const _)) fun x => ?_
    rcases min_choice 1 ((x - a) ^ 2 / 4) with h | h
    · simp only [g, h, mul_one]; linarith [Real.exp_pos (-(M / 4) * (x - a) ^ 2)]
    · simp only [g, k, h]
      rw [show -(M * ((x - a) ^ 2 / 4)) = -(M / 4) * (x - a) ^ 2 by ring]
      linarith [Real.exp_pos (-M)]
  have h3 : ∫ x in Ioi a, (k x + Real.exp (-M)) ∂(gaussianReal 0 1) = ∫ x in Ioi a, k x ∂(gaussianReal 0 1) + Real.exp (-M) * tail a := by
    rw [integral_add ik (integrable_const _)]
    simp [tail, Measure.real, mul_comm]
  have hb : 0 < M / 4 := by positivity
  have ie : Integrable fun x : ℝ => Real.exp (-(M / 4) * (x - a) ^ 2) := (integrable_exp_neg_mul_sq hb).comp_sub_right a
  have h4 : ∫ x in Ioi a, k x ∂(gaussianReal 0 1) ≤ phi a * Real.sqrt (Real.pi / M) := by
    rw [set_gauss]
    have h5 : ∫ x in Ioi a, phi x * k x ≤ ∫ x in Ioi a, phi a * k x := by
      refine setIntegral_mono_on ?_ (ie.integrableOn.const_mul _) measurableSet_Ioi fun x hx => ?_
      · refine Integrable.mono' (ie.integrableOn.const_mul (phi a)) ?_ ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun x hx => ?_))
        · exact ((measurable_gaussianPDFReal 0 1).mul hkm).aestronglyMeasurable
        · rw [Real.norm_eq_abs, abs_of_pos (mul_pos (phi_pos x) (Real.exp_pos _))]
          exact mul_le_mul_of_nonneg_right (phi_anti ha (le_of_lt hx)) (Real.exp_pos _).le
      · exact mul_le_mul_of_nonneg_right (phi_anti ha (le_of_lt hx)) (Real.exp_pos _).le
    refine h5.trans (le_of_eq ?_)
    rw [integral_const_mul]
    congr 1
    have h6 : ∫ x in Ioi a, k x = ∫ x in Ioi (0:ℝ), Real.exp (-(M / 4) * x ^ 2) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi,
        ← integral_sub_right_eq_self (fun x => (Ioi (0:ℝ)).indicator (fun x => Real.exp (-(M / 4) * x ^ 2)) x) a]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      by_cases h : a < x <;> simp [k, h]
    rw [h6, integral_gaussian_Ioi, show Real.pi / (M / 4) = 2 ^ 2 * (Real.pi / M) by field_simp; norm_num, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
    ring
  rw [h1]; linarith

/-- The loss at the chosen cap. -/
theorem bite_large {a L : ℝ} (ha : 1 ≤ a) (hL : 1 ≤ L) : tail a * (1 - 5 / L) ≤ ∫ x, bite (2 * (a * L) ^ 2) a x ∂(gaussianReal 0 1) := by
  have ha0 : 0 < a := by linarith
  have hL0 : 0 < L := by linarith
  have haL : 1 ≤ a * L := one_le_mul_of_one_le_of_one_le ha hL
  have hp : 0 ≤ tail a := measureReal_nonneg
  refine le_trans ?_ (bite_mean (by positivity) ha0.le)
  have h1 : Real.sqrt (Real.pi / (2 * (a * L) ^ 2)) ≤ 2 / (a * L) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    have := Real.pi_le_four
    nlinarith [sq_nonneg (a * L)]
  have h2 : phi a * Real.sqrt (Real.pi / (2 * (a * L) ^ 2)) ≤ 4 * tail a / L := by
    refine (mul_le_mul (phi_le_tail ha) h1 (Real.sqrt_nonneg _) (by positivity)).trans (le_of_eq ?_)
    field_simp; ring
  have h3 : Real.exp (-(2 * (a * L) ^ 2)) ≤ 1 / L := by
    rw [Real.exp_neg, ← one_div]
    refine one_div_le_one_div_of_le hL0 ?_
    have h4 := Real.add_one_le_exp (2 * (a * L) ^ 2)
    have h5 : L ≤ a * L := le_mul_of_one_le_left hL0.le ha
    nlinarith
  have h4 := mul_le_mul_of_nonneg_right h3 hp
  have e : tail a * (1 - 5 / L) = tail a - (4 * tail a / L + 1 / L * tail a) := by ring
  rw [e]; linarith

/-- The largest loss is at least the sum of the losses less the pairs. -/
theorem union_low {ι : Type*} [DecidableEq ι] (s : Finset ι) {u v : ι → ℝ} {F : ℝ} (h0 : ∀ i, 0 ≤ u i) (hv : ∀ i, v i = 0 ∨ v i = 1) (h1 : ∀ i, u i ≤ v i)
    (hF : 0 ≤ F) (h : ∀ i ∈ s, u i ≤ F) : ∑ i ∈ s, u i ≤ F + ∑ i ∈ s, ∑ j ∈ s.erase i, v i * v j := by
  have hv0 (i) : 0 ≤ v i := (h0 i).trans (h1 i)
  have hpair (i) : 0 ≤ ∑ j ∈ s.erase i, v i * v j := Finset.sum_nonneg fun j _ => mul_nonneg (hv0 i) (hv0 j)
  by_cases hs : ∃ i ∈ s, v i = 1
  · obtain ⟨i, hi, h2⟩ := hs
    rw [← Finset.add_sum_erase s u hi]
    refine add_le_add (h i hi) (le_trans ?_ (Finset.single_le_sum (fun j _ => hpair j) hi))
    exact Finset.sum_le_sum fun j _ => by rw [h2, one_mul]; exact h1 j
  · push Not at hs
    rw [Finset.sum_eq_zero fun i hi => le_antisymm ((h1 i).trans_eq ((hv i).resolve_right (hs i hi))) (h0 i)]
    exact add_nonneg hF (Finset.sum_nonneg fun i _ => hpair i)

variable (Δ : Simplex r)

theorem face_pair {l i j : Fin (r + 1)} (hi : i ≠ l) (hj : j ≠ l) (hij : i ≠ j) : ⟪face Δ l i, face Δ l j⟫ = 1 / 2 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt two_pos.le
  have h3 : Real.sqrt 2 ≠ 0 := by positivity
  rw [face, face, inner_neg_neg, real_inner_smul_left, real_inner_smul_right, Δ.dir_inner hi hj, if_neg hij, ← mul_assoc, ← mul_inv, h2]; norm_num

/-- The chance that two facets are both crossed. -/
theorem both_le {a : ℝ} (ha : 1 ≤ a) {l i j : Fin (r + 1)} (hi : i ≠ l) (hj : j ≠ l) (hij : i ≠ j) :
    ∫ z, (Ioi a).indicator (fun _ => (1:ℝ)) ⟪face Δ l i, z⟫ * (Ioi a).indicator (fun _ => 1) ⟪face Δ l j, z⟫ ∂(stdGaussian (Ev r)) ≤ tail a * Real.exp (-(a ^ 2 / 8)) := by
  let T : Set (Ev r) := {z | 2 * a < ⟪face Δ l i + face Δ l j, z⟫}
  have hT : MeasurableSet T := measurableSet_lt measurable_const (by fun_prop)
  have hn : ⟪face Δ l i + face Δ l j, act (1 : Mt r) (face Δ l i + face Δ l j)⟫ = 2 + 2 * (1 / 2) := by
    rw [act_one, inner_add_left, inner_add_right, inner_add_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, face_norm Δ hi, face_norm Δ hj,
      face_pair Δ hi hj hij, face_pair Δ hj hi hij.symm]; norm_num
  have h1 := gau_tail (M := (1 : Mt r)) PosSemidef.one (u := face Δ l i + face Δ l j) (by rw [hn]; norm_num) (2 * a)
  rw [hn, gau_one] at h1
  have h2 := pair_tail (a := a) (q := 1 / 2) (by linarith) (by norm_num) (by norm_num)
  rw [← h1, show a ^ 2 * (1 - 1 / 2) / 4 = a ^ 2 / 8 by ring] at h2
  refine le_trans ?_ h2
  have h3 : (stdGaussian (Ev r)).real T = ∫ z, T.indicator (fun _ => (1:ℝ)) z ∂(stdGaussian (Ev r)) := by
    rw [integral_indicator hT]; simp [Measure.real]
  have h4 (z : Ev r) : (Ioi a).indicator (fun _ => (1:ℝ)) ⟪face Δ l i, z⟫ * (Ioi a).indicator (fun _ => 1) ⟪face Δ l j, z⟫ ≤ T.indicator (fun _ => (1:ℝ)) z := by
    have h5 : 0 ≤ T.indicator (fun _ => (1:ℝ)) z := indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases h6 : a < ⟪face Δ l i, z⟫
    · by_cases h7 : a < ⟪face Δ l j, z⟫
      · have h8 : z ∈ T := by show 2 * a < _; rw [inner_add_left]; linarith
        simp [h6, h7, h8]
      · simpa [h7] using h5
    · simpa [h6] using h5
  refine (integral_mono_of_nonneg (Eventually.of_forall fun z => mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _) (indicator_nonneg (fun _ _ => zero_le_one) _))
    ((integrable_const (1:ℝ)).indicator hT) (Eventually.of_forall h4)).trans h3.ge

theorem bite_dent {M a : ℝ} (hM : 0 ≤ M) {l j : Fin (r + 1)} (hj : j ≠ l) (z : Ev r) :
    bite M a ⟪face Δ l j, z⟫ ≤ 1 - Real.exp (-(M * dent Δ (-(Real.sqrt 2 * a)) l z)) := by
  by_cases h : a < ⟪face Δ l j, z⟫
  · rw [bite, indicator_of_mem (mem_Ioi.mpr h)]
    have h1 := push_ge Δ (-(Real.sqrt 2 * a)) hj z
    rw [real_inner_comm, face_dir] at h1
    have h2 : 0 < Real.sqrt 2 := by positivity
    have h3 : ⟪face Δ l j, z⟫ - a ≤ ‖Δ.push (-(Real.sqrt 2 * a)) l z‖ := le_of_mul_le_mul_left (by linarith) h2
    have h4 := pow_le_pow_left₀ (sub_nonneg.mpr h.le) h3 2
    refine sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left (min_le_min le_rfl ?_) hM))) _
    linarith
  · rw [bite, indicator_of_notMem (fun h' => h (mem_Ioi.mp h'))]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hM (dent_nonneg Δ _ l z))))

/-- The mass lost at one label. -/
theorem loss_low {a L : ℝ} (ha : 1 ≤ a) (hL : 1 ≤ L) (hLa : L ≤ a) (l : Fin (r + 1)) :
    r * tail a * (1 - (5 + 8 * r) / L) ≤ ∫ z, (1 - Real.exp (-(2 * (a * L) ^ 2 * dent Δ (-(Real.sqrt 2 * a)) l z))) ∂(stdGaussian (Ev r)) := by
  have hM : 0 ≤ 2 * (a * L) ^ 2 := by positivity
  have hL0 : 0 < L := by linarith
  have hp : 0 ≤ tail a := measureReal_nonneg
  let I : Fin (r + 1) → Ev r → ℝ := fun j z => (Ioi a).indicator (fun _ => 1) ⟪face Δ l j, z⟫
  have hIm (j) : Measurable (I j) := (measurable_const.indicator measurableSet_Ioi).comp (by fun_prop : Measurable fun z : Ev r => ⟪face Δ l j, z⟫)
  have hI (j) (z) : I j z = 0 ∨ I j z = 1 := by
    by_cases h : a < ⟪face Δ l j, z⟫ <;> simp [I, h]
  have iI (i j) : Integrable (fun z => I i z * I j z) (stdGaussian (Ev r)) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) ((hIm i).mul (hIm j)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rcases hI i z with h | h <;> rcases hI j z with h' | h' <;> simp [h, h']
  have iF : Integrable (fun z => 1 - Real.exp (-(2 * (a * L) ^ 2 * dent Δ (-(Real.sqrt 2 * a)) l z))) (stdGaussian (Ev r)) :=
    (integrable_const (1:ℝ)).sub (soft_int Δ (-(Real.sqrt 2 * a)) hM l)
  have iP : Integrable (fun z => ∑ i ∈ Finset.univ.erase l, ∑ j ∈ (Finset.univ.erase l).erase i, I i z * I j z) (stdGaussian (Ev r)) :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iI i j
  have iB (j) : Integrable (fun z : Ev r => bite (2 * (a * L) ^ 2) a ⟪face Δ l j, z⟫) (stdGaussian (Ev r)) := bite_int hM a (by fun_prop)
  have h1 : ∑ j ∈ Finset.univ.erase l, ∫ z, bite (2 * (a * L) ^ 2) a ⟪face Δ l j, z⟫ ∂(stdGaussian (Ev r)) ≤
      ∫ z, (1 - Real.exp (-(2 * (a * L) ^ 2 * dent Δ (-(Real.sqrt 2 * a)) l z))) ∂(stdGaussian (Ev r)) +
        ∑ i ∈ Finset.univ.erase l, ∑ j ∈ (Finset.univ.erase l).erase i, ∫ z, I i z * I j z ∂(stdGaussian (Ev r)) := by
    have e : ∑ i ∈ Finset.univ.erase l, ∑ j ∈ (Finset.univ.erase l).erase i, ∫ z, I i z * I j z ∂(stdGaussian (Ev r)) =
        ∫ z, ∑ i ∈ Finset.univ.erase l, ∑ j ∈ (Finset.univ.erase l).erase i, I i z * I j z ∂(stdGaussian (Ev r)) := by
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => iI i j]
      exact Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun j _ => iI i j).symm
    rw [e, ← integral_finsetSum _ fun j _ => iB j, ← integral_add iF iP]
    refine integral_mono (integrable_finsetSum _ fun j _ => iB j) (iF.add iP) fun z => ?_
    exact union_low _ (fun j => (bite_mem hM a _).1) (fun j => hI j z) (fun j => (bite_mem hM a _).2)
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hM (dent_nonneg Δ _ l z))))) fun j hj => bite_dent Δ hM (Finset.ne_of_mem_erase hj) z
  have hcard : ((Finset.univ.erase l).card : ℝ) = r := by simp
  have h2 : r * (tail a * (1 - 5 / L)) ≤ ∑ j ∈ Finset.univ.erase l, ∫ z, bite (2 * (a * L) ^ 2) a ⟪face Δ l j, z⟫ ∂(stdGaussian (Ev r)) := by
    rw [← hcard, ← nsmul_eq_mul]
    refine Finset.card_nsmul_le_sum _ _ _ fun j hj => ?_
    have h3 := bite_large ha hL
    rw [← score_law (face_norm Δ (Finset.ne_of_mem_erase hj)), integral_map (by fun_prop) (bite_meas _ _).aestronglyMeasurable] at h3
    exact h3
  have he : Real.exp (-(a ^ 2 / 8)) ≤ 8 / L := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    have := Real.add_one_le_exp (a ^ 2 / 8)
    nlinarith
  have h4 : ∑ i ∈ Finset.univ.erase l, ∑ j ∈ (Finset.univ.erase l).erase i, ∫ z, I i z * I j z ∂(stdGaussian (Ev r)) ≤ r * (r * (tail a * (8 / L))) := by
    rw [← hcard, ← nsmul_eq_mul, ← nsmul_eq_mul]
    refine Finset.sum_le_card_nsmul _ _ _ fun i hi => ?_
    refine (Finset.sum_le_card_nsmul _ _ (tail a * (8 / L)) fun j hj => ?_).trans ?_
    · have hj' := Finset.mem_erase.mp hj
      exact (both_le Δ ha (Finset.ne_of_mem_erase hi) (Finset.ne_of_mem_erase hj'.2) hj'.1.symm).trans (mul_le_mul_of_nonneg_left he hp)
    · exact nsmul_le_nsmul_left (by positivity) (Finset.card_le_card (Finset.erase_subset _ _))
  have e : r * tail a * (1 - (5 + 8 * r) / L) = r * (tail a * (1 - 5 / L)) - r * (r * (tail a * (8 / L))) := by ring
  rw [e]; linarith

variable (hr : 0 < r) (W : Systems r (coin r))

/-- One compatible pair bounds the unrestricted threshold from below. -/
theorem all_ge_of_cost (S : Sched r) {t c : ℝ} (hc : 0 ≤ c) (h : ∀ D, Meets (W.sys S).flow Δ t D → c * budget S.clock S.rated ≤ (W.sys S).flow.cost S.rated D) :
    c ≤ deltaAll Δ hr W t := by
  have hV := budget_pos (C := S.clock) S.rated hr
  have h1 : Real.sqrt c ≤ (trial (W.sys S).flow S.rated Δ hr).price t := by
    refine le_csInf ((trial (W.sys S).flow S.rated Δ hr).feasible t) ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [size, ← Real.sqrt_div ((W.sys S).flow.cost_nonneg _ hD.2.1)]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hV]
    exact h D hD
  have h3 : (trial (W.sys S).flow S.rated Δ hr).price t ≤ (allGame Δ hr W).root t := le_ciInf fun s => (allGame Δ hr W).below s S t
  have h4 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (h1.trans h3) 2
  rw [Real.sq_sqrt hc] at h4
  exact h4

/-- **Theorem 2, the unrestricted upper bound on observations per dimension**:
`p α_all ≤ log a + log log a + C`. -/
theorem all_ge_tail {a : ℝ} (ha : 1 ≤ a) (hB : 2 * (5 + 8 * r) ≤ Real.log a) :
    tail a / (Real.log a + Real.log (Real.log a) + 1 + 4 * (5 + 8 * r)) ≤ deltaAll Δ hr W (-(Real.sqrt 2 * a)) := by
  set L := Real.log a with hLdef
  set B : ℝ := 5 + 8 * r with hBdef
  have hr' : (0:ℝ) < r := by exact_mod_cast hr
  have hB0 : 5 ≤ B := by rw [hBdef]; linarith
  have hL : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have ha0 : 0 < a := by linarith
  have hLa : L ≤ a := (Real.log_le_sub_one_of_pos ha0).trans (by linarith)
  have hp : 0 ≤ tail a := measureReal_nonneg
  have hlL : 0 ≤ Real.log L := Real.log_nonneg hL
  have hlL2 : Real.log L ≤ L - 1 := Real.log_le_sub_one_of_pos hL0
  have hε : 0 < 1 / (a * L) ^ 2 := by positivity
  have hV : (melt r (1 / (a * L) ^ 2) hε).budget ≤ r * (2 * (L + Real.log L + 1)) := by
    rw [melt_budget, one_div_one_div]
    exact mul_le_mul_of_nonneg_left (Rare.price_volume ha0 hL0 rfl (one_le_mul_of_one_le_of_one_le ha hL)) hr'.le
  refine all_ge_of_cost Δ hr W (melt r (1 / (a * L) ^ 2) hε) (by positivity) fun D hD => ?_
  rw [clock_budget Nat.one_pos (W.sys _), (W.sys _).flow_cost Nat.one_pos hD.2.1]
  refine le_trans ?_ (melt_cost hε Δ _ (W.sys _) hD)
  have h1 : r * tail a * (1 - B / L) ≤ ((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, (1 - Real.exp (-(2 / (1 / (a * L) ^ 2) * dent Δ (-(Real.sqrt 2 * a)) l z))) ∂(stdGaussian (Ev r)) := by
    rw [le_inv_mul_iff₀ (by positivity)]
    have h2 := Finset.card_nsmul_le_sum Finset.univ (fun l => ∫ z, (1 - Real.exp (-(2 / (1 / (a * L) ^ 2) * dent Δ (-(Real.sqrt 2 * a)) l z))) ∂(stdGaussian (Ev r)))
      (r * tail a * (1 - B / L)) fun l _ => by
        have e : 2 / (1 / (a * L) ^ 2) = 2 * (a * L) ^ 2 := by field_simp
        rw [e]; exact loss_low Δ ha hL hLa l
    rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    push_cast at h2
    exact h2
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h1 two_pos.le)
  have hden : 0 < L + Real.log L + 1 + 4 * B := by linarith
  refine (mul_le_mul_of_nonneg_left hV (by positivity)).trans ?_
  rw [div_mul_eq_mul_div, div_le_iff₀ hden]
  have key : L + Real.log L + 1 ≤ (1 - B / L) * (L + Real.log L + 1 + 4 * B) := by
    have h5 : B / L ≤ 1 / 2 := by rw [div_le_iff₀ hL0]; linarith
    have h6 : B / L * (L + Real.log L + 1) ≤ 2 * B := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hL0]; nlinarith
    nlinarith
  have := mul_le_mul_of_nonneg_left key (by positivity : 0 ≤ 2 * (r * tail a))
  linarith
end Multi
#print axioms Multi.all_ge_tail
