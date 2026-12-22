import Course
import Recast
import Named
import Access.Prepend
/-! A displacement of the inputs, read as the record of a row. The first shift carries the label, the later ones are the
changes of the prediction, and a last step without noise carries what is not yet predicted. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Input inputs before Schedule Rows gauss)
variable {r J : ℕ} (Δ : Simplex r) {S : ℕ → Mt r} (E : Input r J → Fin r → ℝ)

/-- The prediction after some steps, and at the end the displacement itself. -/
def guide (S : ℕ → Mt r) (E : Input r J → Fin r → ℝ) : ℕ → Input r J → Fin r → ℝ
  | 0 => 0
  | k + 1 => if k < J then (inputs J S)[E | before r J k] else E

/-- The schedule with an empty step on either side. -/
def pad (J : ℕ) (S : ℕ → Mt r) (j : ℕ) : Mt r := if j = 0 then 0 else if j ≤ J + 1 then S (j - 1) else 1

theorem pad_schedule (hS : Schedule J S) : Schedule (J + 2) (pad J S) := by
  refine ⟨rfl, ?_, fun j hj => ?_⟩
  · rw [pad, if_neg (by omega), if_neg (by omega)]
  · rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0
      have e : pad J S (0 + 1) - pad J S 0 = 0 := by
        rw [pad, pad, if_neg (by omega), if_pos (by omega), if_pos rfl, sub_zero]; exact hS.zero
      rw [e]; exact PosSemidef.zero
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    by_cases h1 : k < J
    · have e : pad J S (k + 1 + 1) - pad J S (k + 1) = S (k + 1) - S k := by
        rw [pad, pad, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; rfl
      rw [e]; exact hS.mono k h1
    · have hk : k = J := by omega
      subst hk
      have e : pad k S (k + 1 + 1) - pad k S (k + 1) = 0 := by
        rw [pad, pad, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        change 1 - S k = 0
        rw [hS.one, sub_self]
      rw [e]; exact PosSemidef.zero

/-- The record of a row. -/
def unroll (S : ℕ → Mt r) (p : Input r J) : Rows r (J + 1 + 1) :=
  (fun j => if h : 0 < j.1 ∧ j.1 - 1 < J then p.2 ⟨j.1 - 1, h.2⟩ else 0,
    fun j => if j.1 = 0 then ofLp (Δ.v (tint p.1)) else guide S E j.1 p - guide S E (j.1 - 1) p)

variable {E}

theorem guide_memLp (hE : MemLp E 2 (inputs J S)) (k : ℕ) : MemLp (guide S E k) 2 (inputs J S) := by
  rcases k with _ | k
  · exact MemLp.zero
  · rw [guide]; split_ifs
    · exact hE.condExp (by norm_num)
    · exact hE

theorem guide_meas {i k : ℕ} (hk : k < J) (hi : i ≤ k + 1) : Measurable[before r J k] (guide S E i) := by
  rcases i with _ | i
  · exact measurable_const
  · rw [guide, if_pos (by omega)]
    exact stronglyMeasurable_condExp.measurable.mono (Access.before_mono r J (by omega)) le_rfl

theorem guide_all (hm : Measurable E) (k : ℕ) : Measurable (guide S E k) := by
  rcases k with _ | k
  · exact measurable_const
  · rw [guide]; split_ifs
    · exact stronglyMeasurable_condExp.measurable.mono (Access.before_le r J k) le_rfl
    · exact hm

theorem vertex_meas : Measurable fun p : Input r J => ofLp (Δ.v (tint p.1)) :=
  (measurable_of_countable fun l => ofLp (Δ.v l)).comp (tint_meas.comp measurable_fst)

theorem unroll_meas (hm : Measurable E) : Measurable (unroll Δ E S) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) (measurable_pi_iff.2 fun j => ?_)
  · by_cases h : 0 < j.1 ∧ j.1 - 1 < J
    · simp only [dif_pos h]; exact (measurable_pi_apply _).comp measurable_snd
    · simp only [dif_neg h]; exact measurable_const
  · by_cases h : j.1 = 0
    · simp only [if_pos h]; exact vertex_meas Δ
    · simp only [if_neg h]; exact (guide_all hm _).sub (guide_all hm _)

/-- What is recorded before an increment is known before it. -/
theorem unroll_past {k : ℕ} (hk : k < J) : Measurable[before r J k] fun p => ((Access.cut (k + 1) (unroll Δ E S p).1, Access.cut (k + 1 + 1) (unroll Δ E S p).2) : Rows r (J + 1 + 1)) := by
  refine Measurable.prodMk ((@measurable_pi_iff _ _ _ (before r J k) _ _).2 fun j => ?_) ((@measurable_pi_iff _ _ _ (before r J k) _ _).2 fun j => ?_)
  · by_cases h1 : j.1 < k + 1
    · by_cases h : 0 < j.1 ∧ j.1 - 1 < J
      · simp only [Access.cut, if_pos h1, unroll, dif_pos h]
        exact Measurable.mono (inc_meas (r := r) h.2) (Access.before_mono r J (by omega)) le_rfl
      · simp only [Access.cut, if_pos h1, unroll, dif_neg h]; exact measurable_const
    · simp only [Access.cut, if_neg h1]; exact measurable_const
  · by_cases h1 : j.1 < k + 1 + 1
    · by_cases h : j.1 = 0
      · simp only [Access.cut, if_pos h1, unroll, if_pos h]
        exact (measurable_of_countable fun l => ofLp (Δ.v l)).comp (tint_meas.comp (seed_known k))
      · simp only [Access.cut, if_pos h1, unroll, if_neg h]
        exact (measurable_fst.sub measurable_snd).comp ((guide_meas (E := E) (S := S) hk (by omega : j.1 ≤ k + 1)).prodMk (guide_meas (E := E) (S := S) hk (by omega : j.1 - 1 ≤ k + 1)))
    · simp only [Access.cut, if_neg h1]; exact measurable_const

theorem unroll_fst (p : Input r J) : ∑ j, (unroll Δ E S p).1 j = ∑ j, p.2 j := by
  have h1 : (unroll Δ E S p).1 0 = 0 := by simp [unroll]
  have h2 : (unroll Δ E S p).1 (Fin.last (J + 1)) = 0 := by simp [unroll]
  rw [Fin.sum_univ_castSucc, h2, add_zero, Fin.sum_univ_succ]
  have h3 : (unroll Δ E S p).1 (Fin.castSucc 0) = 0 := h1
  rw [h3, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h4 : 0 < (Fin.castSucc j.succ : Fin (J + 1 + 1)).1 ∧ (Fin.castSucc j.succ : Fin (J + 1 + 1)).1 - 1 < J := by simp
  exact dif_pos h4

/-- The later shifts add up to what is not yet predicted. -/
theorem unroll_snd (p : Input r J) {i : ℕ} (hi : i ≤ J + 1) : ∑ j : Fin (J + 1 + 1), (if i < j.1 then (unroll Δ E S p).2 j else 0) = E p - guide S E i p := by
  let F : ℕ → Fin r → ℝ := fun j => if j = 0 then ofLp (Δ.v (tint p.1)) else guide S E j p - guide S E (j - 1) p
  have h1 : ∑ j : Fin (J + 1 + 1), (if i < j.1 then (unroll Δ E S p).2 j else 0) = ∑ j ∈ Finset.range (J + 1 + 1), if i < j then F j else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if i < j then F j else 0) _
  rw [h1, ← Finset.sum_filter]
  have h2 : (Finset.range (J + 1 + 1)).filter (i < ·) = Finset.Ico (i + 1) (J + 1 + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h2, ← Finset.sum_Ico_add' F i (J + 1) 1]
  have h3 : ∑ x ∈ Finset.Ico i (J + 1), F (x + 1) = ∑ x ∈ Finset.Ico i (J + 1), (guide S E (x + 1) p - guide S E x p) :=
    Finset.sum_congr rfl fun x _ => if_neg (Nat.succ_ne_zero x)
  rw [h3, Finset.sum_Ico_sub (fun x => guide S E x p) hi]
  congr 1
  rw [guide, if_neg (lt_irrefl J)]

theorem unroll_indep (hm : Measurable E) (hS : Schedule J S) (j : Fin (J + 1 + 1)) :
    ((inputs J S).map (unroll Δ E S)).map (fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j)) =
      (((inputs J S).map (unroll Δ E S)).map fun x => (Access.cut j x.1, Access.cut (j + 1) x.2)).prod (gauss (pad J S (j + 1) - pad J S j)) := by
  have hR := unroll_meas Δ (S := S) hm
  have hc : Measurable fun x : Rows r (J + 1 + 1) => ((Access.cut j x.1, Access.cut (j + 1) x.2) : Rows r (J + 1 + 1)) := by fun_prop
  have hx : Measurable fun x : Rows r (J + 1 + 1) => x.1 j := (measurable_pi_apply _).comp measurable_fst
  have hP : IsProbabilityMeasure ((inputs J S).map (unroll Δ E S)) := Measure.isProbabilityMeasure_map hR.aemeasurable
  by_cases h : 0 < j.1 ∧ j.1 - 1 < J
  · obtain ⟨k, hk⟩ : ∃ k, j.1 = k + 1 := ⟨j.1 - 1, by omega⟩
    have hkJ : k < J := by omega
    have e1 : (fun x : Rows r (J + 1 + 1) => x.1 j) ∘ unroll Δ E S = fun p => p.2 ⟨k, hkJ⟩ := by
      funext p
      change (unroll Δ E S p).1 j = _
      have h4 : (⟨j.1 - 1, h.2⟩ : Fin J) = ⟨k, hkJ⟩ := Fin.ext (by change j.1 - 1 = k; omega)
      simp only [unroll, dif_pos h, h4]
    have hI : IndepFun (fun p => ((Access.cut j (unroll Δ E S p).1, Access.cut (j + 1) (unroll Δ E S p).2) : Rows r (J + 1 + 1))) (fun p : Input r J => p.2 ⟨k, hkJ⟩) (inputs J S) := by
      have h1 := (IndepFun_iff_Indep _ _ _).mp (inputs_indep (S := S) (⟨k, hkJ⟩ : Fin J))
      have h2 := unroll_past Δ (E := E) (S := S) hkJ
      rw [← hk] at h2
      exact (indep_of_indep_of_le_right h1 h2.comap_le).symm
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map (hc.comp hR).aemeasurable ((measurable_pi_apply (⟨k, hkJ⟩ : Fin J)).comp measurable_snd).aemeasurable).1 hI
    have e2 : pad J S (j + 1) - pad J S j = S (k + 1) - S k := by
      rw [hk, pad, pad, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; rfl
    rw [Measure.map_map (hc.prodMk hx) hR, Measure.map_map hc hR, e2, ← inputs_inc (S := S) ⟨k, hkJ⟩]
    refine Eq.trans ?_ h3
    congr 1
    funext p
    exact Prod.ext rfl (congrFun e1 p)
  · have e1 (p : Input r J) : (unroll Δ E S p).1 j = 0 := by simp only [unroll, dif_neg h]
    have e2 : pad J S (j + 1) - pad J S j = 0 := by
      rcases Nat.eq_zero_or_pos j.1 with h0 | h0
      · rw [h0, pad, pad, if_neg (by omega), if_pos (by omega), if_pos rfl, sub_zero]; exact hS.zero
      · have hj : j.1 = J + 1 := by have := j.2; omega
        rw [hj, pad, pad, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        change 1 - S J = 0
        rw [hS.one, sub_self]
    rw [e2, Access.gauss_null, Measure.prod_dirac, Measure.map_map (hc.prodMk hx) hR, Measure.map_map hc hR, Measure.map_map (by fun_prop) (hc.comp hR)]
    congr 1
    funext p
    exact Prod.ext rfl (e1 p)

theorem unroll_memLp (hE : MemLp E 2 (inputs J S)) : MemLp (unroll Δ E S) 2 (inputs J S) := by
  refine memLp_prod_iff.2 ⟨memLp_pi_iff.2 fun j => ?_, memLp_pi_iff.2 fun j => ?_⟩
  · by_cases h : 0 < j.1 ∧ j.1 - 1 < J
    · simp only [unroll, dif_pos h]
      have h1 := Access.gauss_memLp (S ((⟨j.1 - 1, h.2⟩ : Fin J) + 1) - S (⟨j.1 - 1, h.2⟩ : Fin J))
      rw [← inputs_inc (S := S) ⟨j.1 - 1, h.2⟩] at h1
      exact h1.comp_of_map ((measurable_pi_apply _).comp measurable_snd).aemeasurable
    · simp only [unroll, dif_neg h]; exact MemLp.zero
  · by_cases h : j.1 = 0
    · simp only [unroll, if_pos h]
      have h2 : ∀ l, ‖(ofLp (Δ.v l) : Fin r → ℝ)‖ ≤ ∑ l, ‖(ofLp (Δ.v l) : Fin r → ℝ)‖ := fun l =>
        Finset.single_le_sum (f := fun l => ‖(ofLp (Δ.v l) : Fin r → ℝ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
      exact MemLp.of_bound (vertex_meas Δ).aestronglyMeasurable _ (Eventually.of_forall fun p => h2 _)
    · simp only [unroll, if_neg h]
      exact (guide_memLp hE _).sub (guide_memLp hE _)

theorem later_sum (i : ℕ) : Measurable fun x : Rows r (J + 1 + 1) => ∑ j : Fin (J + 1 + 1), if i < j.1 then x.2 j else 0 := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  split_ifs
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact measurable_const

theorem on_meas (t u : ℝ) :
    MeasurableSet {x : Rows r (J + 1 + 1) | toLp 2 (∑ j, x.1 j + u • ∑ j : Fin (J + 1 + 1), if 0 < j.1 then x.2 j else 0) ∈ Δ.cone (name Δ (x.2 0)) t} := by
  have h1 : Measurable fun x : Rows r (J + 1 + 1) => ∑ j, x.1 j := by fun_prop
  have h2 : Measurable fun x : Rows r (J + 1 + 1) => (toLp 2 (∑ j, x.1 j + u • ∑ j : Fin (J + 1 + 1), if 0 < j.1 then x.2 j else 0) : Ev r) :=
    toLp_meas.comp (h1.add ((later_sum 0).const_smul u))
  have h3 : Measurable fun x : Rows r (J + 1 + 1) => name Δ (x.2 0) := first_name Δ (J + 1)
  have e : {x : Rows r (J + 1 + 1) | toLp 2 (∑ j, x.1 j + u • ∑ j : Fin (J + 1 + 1), if 0 < j.1 then x.2 j else 0) ∈ Δ.cone (name Δ (x.2 0)) t} =
      ⋃ l, (fun x : Rows r (J + 1 + 1) => name Δ (x.2 0)) ⁻¹' {l} ∩ (fun x : Rows r (J + 1 + 1) => (toLp 2 (∑ j, x.1 j + u • ∑ j : Fin (J + 1 + 1), if 0 < j.1 then x.2 j else 0) : Ev r)) ⁻¹' Δ.cone l t := by
    ext x; simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff, exists_eq_left']
  rw [e]
  exact MeasurableSet.iUnion fun l => (h3 (measurableSet_singleton l)).inter (h2 (Δ.cone_closed l t).measurableSet)

theorem dot_meas (a : Fin r → ℝ) : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by
  unfold dotProduct; fun_prop

theorem unroll_late (hS : Schedule J S) (hm : Measurable E) {e : ℝ} (he : 0 ≤ e)
    (htot : ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ E p) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ a + e * (a ⬝ᵥ a))
    (hdel : ∀ j < J, ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ (E p - ((inputs J S)[E | before r J j]) p)) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ (1 - S (j + 1)) *ᵥ a + e * (a ⬝ᵥ a))
    {i : ℕ} (hi : i < J + 1 + 1) (a : Fin r → ℝ) :
    ∫ x, (a ⬝ᵥ ∑ j : Fin (J + 1 + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂((inputs J S).map (unroll Δ E S)) ≤
      a ⬝ᵥ (1 - pad J S (i + 1)) *ᵥ a + e * (a ⬝ᵥ a) := by
  have h1 : Measurable fun x : Rows r (J + 1 + 1) => (a ⬝ᵥ ∑ j : Fin (J + 1 + 1), if i < j.1 then x.2 j else 0) ^ 2 :=
    (dot_meas a).comp (later_sum i)
  rw [integral_map (unroll_meas Δ (S := S) hm).aemeasurable h1.aestronglyMeasurable]
  have h2 (p : Input r J) : (a ⬝ᵥ ∑ j : Fin (J + 1 + 1), if i < j.1 then (unroll Δ E S p).2 j else 0) ^ 2 = (a ⬝ᵥ (E p - guide S E i p)) ^ 2 := by
    rw [unroll_snd Δ p (Nat.lt_succ_iff.1 hi)]
  simp_rw [h2]
  rcases i with _ | k
  · have e1 : pad J S (0 + 1) = 0 := by rw [pad, if_neg (by omega), if_pos (by omega)]; exact hS.zero
    rw [e1, sub_zero, one_mulVec]
    simpa [guide] using htot a
  · by_cases hk : k < J
    · have e1 : pad J S (k + 1 + 1) = S (k + 1) := by rw [pad, if_neg (by omega), if_pos (by omega)]; rfl
      rw [e1]
      simp only [guide, if_pos hk]
      exact hdel k hk a
    · have e1 : pad J S (k + 1 + 1) = 1 := by rw [pad, if_neg (by omega), if_neg (by omega)]
      rw [e1, sub_self, zero_mulVec, dotProduct_zero, zero_add]
      simp only [guide, if_neg hk, sub_self, dotProduct_zero]
      have : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      simpa using mul_nonneg he this

/-- **A displacement that nearly keeps to its schedule and meets the margins gives a traced law.** -/
theorem unroll_traced (hS : Schedule J S) (hm : Measurable E) (hE : MemLp E 2 (inputs J S)) {t u e : ℝ} (he : 0 ≤ e)
    (htot : ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ E p) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ a + e * (a ⬝ᵥ a))
    (hdel : ∀ j < J, ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ (E p - ((inputs J S)[E | before r J j]) p)) ^ 2 ∂(inputs J S) ≤ a ⬝ᵥ (1 - S (j + 1)) *ᵥ a + e * (a ⬝ᵥ a))
    (hon : ∀ p : Input r J, toLp 2 (∑ j, p.2 j + u • E p) ∈ Δ.cone (tint p.1) t) :
    Traced Δ t u e (J + 1) (pad J S) ((inputs J S).map (unroll Δ E S)) := by
  have hR := unroll_meas Δ (S := S) hm
  have hname : Measurable fun x : Rows r (J + 1 + 1) => name Δ (x.2 0) := first_name Δ (J + 1)
  have h0 (p : Input r J) : (unroll Δ E S p).2 0 = ofLp (Δ.v (tint p.1)) := by simp [unroll]
  refine ⟨Measure.isProbabilityMeasure_map hR.aemeasurable, pad_schedule hS, ?_, ?_, fun j => unroll_indep Δ hm hS j, fun i hi a => ?_, ?_, ?_⟩
  · rw [pad, if_neg (by omega), if_pos (by omega)]; exact hS.zero
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hR.aemeasurable).2 (unroll_memLp Δ hE)
  · exact unroll_late Δ hS hm he htot hdel hi a
  · rw [Measure.map_map hname hR]
    have e1 : (fun x : Rows r (J + 1 + 1) => name Δ (x.2 0)) ∘ unroll Δ E S = tint ∘ Prod.fst := by
      funext p
      change name Δ ((unroll Δ E S p).2 0) = _
      rw [h0, name_v]; rfl
    rw [e1, ← Measure.map_map tint_meas measurable_fst, inputs_fst, tint_law]
  · have h1 := on_meas Δ (J := J) t u
    rw [ae_map_iff hR.aemeasurable h1]
    refine Eventually.of_forall fun p => ?_
    rw [unroll_fst, unroll_snd Δ p (Nat.zero_le _), h0, name_v]
    simpa [guide] using hon p
end Multi
#print axioms Multi.unroll_traced
