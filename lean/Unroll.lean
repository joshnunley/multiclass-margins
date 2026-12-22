import Course
import Recast
import Named
import Access.Prepend
/-! Information that grows with a Gaussian input at each step, and a displacement read as the record of a row. The first shift
carries the label, the later ones are the changes of the prediction, and a last step without noise carries what is not yet
predicted. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Schedule Rows gauss)

/-- A label known at the start, and information that grows with a Gaussian input at each step. The input is independent of
what is known before it. -/
structure Feed {r : ℕ} (J : ℕ) (S : ℕ → Mt r) {Ω : Type*} [m0 : MeasurableSpace Ω] (P : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (l : Ω → Fin (r + 1)) (G : Fin J → Ω → Fin r → ℝ) : Prop where
  le : ∀ j, F j ≤ m0
  mono : Monotone F
  lab : Measurable[F 0] l
  law : P.map l = die r
  known : ∀ j : Fin J, Measurable[F (j + 1)] (G j)
  new : ∀ j : Fin J, Indep (MeasurableSpace.comap (G j) inferInstance) (F j) P
  inc : ∀ j : Fin J, P.map (G j) = gauss (S (j + 1) - S j)

/-- A displacement that is unpredictable at most as much as the schedule allows, up to `e`. -/
structure Slow {r : ℕ} (J : ℕ) (S : ℕ → Mt r) {Ω : Type*} [m0 : MeasurableSpace Ω] (P : Measure Ω) (F : ℕ → MeasurableSpace Ω)
    (e : ℝ) (D : Ω → Fin r → ℝ) : Prop where
  meas : Measurable D
  sq : MemLp D 2 P
  total : ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ D p) ^ 2 ∂P ≤ a ⬝ᵥ a + e * (a ⬝ᵥ a)
  delay : ∀ j < J, ∀ a : Fin r → ℝ, ∫ p, (a ⬝ᵥ (D p - (P[D | F j]) p)) ^ 2 ∂P ≤ a ⬝ᵥ (1 - S (j + 1)) *ᵥ a + e * (a ⬝ᵥ a)

variable {r J : ℕ} (Δ : Simplex r) {S : ℕ → Mt r} {Ω : Type*} [m0 : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {F : ℕ → MeasurableSpace Ω}
  {l : Ω → Fin (r + 1)} {G : Fin J → Ω → Fin r → ℝ} (E : Ω → Fin r → ℝ)

section Feed
variable (w : Feed J S P F l G)
include w

theorem Feed.lab_meas : Measurable l := w.lab.mono (w.le 0) le_rfl
theorem Feed.inc_meas (j : Fin J) : Measurable (G j) := (w.known j).mono (w.le _) le_rfl
theorem Feed.inc_memLp (j : Fin J) : MemLp (G j) 2 P := by
  have h := Access.gauss_memLp (S (j + 1) - S j)
  rw [← w.inc j] at h
  exact h.comp_of_map (w.inc_meas j).aemeasurable
theorem Feed.sum_meas : Measurable fun p => ∑ j, G j p := Finset.measurable_fun_sum _ fun j _ => w.inc_meas j
theorem Feed.sum_memLp : MemLp (fun p => ∑ j, G j p) 2 P := memLp_finsetSum _ fun j _ => w.inc_memLp j

omit w in
theorem gauss_add {A B : Mt r} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((gauss A).prod (gauss B)).map (fun p : (Fin r → ℝ) × (Fin r → ℝ) => p.1 + p.2) = gauss (A + B) := by
  have := Measure.isProbabilityMeasure_map (μ := (gauss A).prod (gauss B)) (f := fun p : (Fin r → ℝ) × (Fin r → ℝ) => p.1 + p.2) (by fun_prop)
  refine Access.gauss_ext (hA.add hB) fun t => ?_
  have h := Access.char_prod_add (μ := gauss A) (ν := gauss B) 1 1 t
  simp only [one_smul] at h
  rw [h, Access.char_gauss hA, Access.char_gauss hB, ← Complex.exp_add]
  congr 1
  simp only [add_mulVec, dotProduct_add]
  push_cast; ring

omit w in
theorem sched_psd (hS : Schedule J S) : ∀ i ≤ J, (S i).PosSemidef := by
  intro i hi
  induction i with
  | zero => rw [hS.zero]; exact PosSemidef.zero
  | succ i ih =>
    have h5 := (ih (by omega)).add (hS.mono i (by omega))
    rwa [add_sub_cancel] at h5

/-- The inputs add up to white noise. -/
theorem Feed.sum_law (hS : Schedule J S) : P.map (fun p => ∑ j, G j p) = gauss (1 : Mt r) := by
  have key : ∀ k ≤ J, P.map (fun p => ∑ j : Fin J, if j.1 < k then G j p else 0) = gauss (S k) := by
    intro k hk
    induction k with
    | zero =>
      simp only [Nat.not_lt_zero, if_false, Finset.sum_const_zero]
      rw [Measure.map_const, measure_univ, one_smul, hS.zero, Access.gauss_null]
    | succ k ih =>
      have ih := ih (by omega)
      have m1 : Measurable[F k] fun p => ∑ j : Fin J, if j.1 < k then G j p else 0 := by
        refine Finset.measurable_fun_sum _ fun j _ => ?_
        split_ifs with h
        · exact (w.known j).mono (w.mono h) le_rfl
        · exact measurable_const
      have m2 := w.inc_meas ⟨k, hk⟩
      have hI : IndepFun (fun p => ∑ j : Fin J, if j.1 < k then G j p else 0) (G ⟨k, hk⟩) P :=
        (indep_of_indep_of_le_right (w.new ⟨k, hk⟩) m1.comap_le).symm
      have h3 := (indepFun_iff_map_prod_eq_prod_map_map (m1.mono (w.le k) le_rfl).aemeasurable m2.aemeasurable).1 hI
      rw [ih, w.inc ⟨k, hk⟩] at h3
      have h4 := gauss_add (sched_psd hS k (by omega)) (hS.mono k hk)
      rw [add_sub_cancel] at h4
      rw [← h4]
      refine Eq.trans ?_ (congrArg (Measure.map fun p : (Fin r → ℝ) × (Fin r → ℝ) => p.1 + p.2) h3)
      rw [Measure.map_map (by fun_prop) ((m1.mono (w.le k) le_rfl).prodMk m2)]
      congr 1
      funext p
      simp only [Function.comp_apply]
      have h5 : G ⟨k, hk⟩ p = ∑ j : Fin J, if j = ⟨k, hk⟩ then G j p else 0 := by simp
      rw [h5, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases h6 : j.1 < k
      · rw [if_pos (by omega), if_pos h6, if_neg (fun h => by rw [h] at h6; exact lt_irrefl _ h6), add_zero]
      · by_cases h7 : j = ⟨k, hk⟩
        · have h8 : j.1 = k := congrArg Fin.val h7
          rw [if_pos (by omega), if_neg h6, if_pos h7, zero_add]
        · have h8 : j.1 ≠ k := fun h => h7 (Fin.ext h)
          rw [if_neg (by omega), if_neg h6, if_neg h7, zero_add]
  have h := key J le_rfl
  rw [hS.one] at h
  rw [← h]
  congr 1
  funext p
  exact Finset.sum_congr rfl fun j _ => (if_pos j.2).symm
end Feed

/-- The prediction after some steps, and at the end the displacement itself. -/
def guide (J : ℕ) (P : Measure Ω) (F : ℕ → MeasurableSpace Ω) (E : Ω → Fin r → ℝ) : ℕ → Ω → Fin r → ℝ
  | 0 => 0
  | k + 1 => if k < J then P[E | F k] else E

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
def unroll (P : Measure Ω) (F : ℕ → MeasurableSpace Ω) (l : Ω → Fin (r + 1)) (G : Fin J → Ω → Fin r → ℝ) (p : Ω) : Rows r (J + 1 + 1) :=
  (fun j => if h : 0 < j.1 ∧ j.1 - 1 < J then G ⟨j.1 - 1, h.2⟩ p else 0,
    fun j => if j.1 = 0 then ofLp (Δ.v (l p)) else guide J P F E j.1 p - guide J P F E (j.1 - 1) p)

variable {E}

section
variable (w : Feed J S P F l G)
include w

omit w in
theorem guide_memLp (hE : MemLp E 2 P) (k : ℕ) : MemLp (guide J P F E k) 2 P := by
  rcases k with _ | k
  · exact MemLp.zero
  · rw [guide]; split_ifs
    · exact hE.condExp (by norm_num)
    · exact hE

theorem guide_meas {i k : ℕ} (hk : k < J) (hi : i ≤ k + 1) : Measurable[F k] (guide J P F E i) := by
  rcases i with _ | i
  · exact measurable_const
  · rw [guide, if_pos (by omega)]
    exact stronglyMeasurable_condExp.measurable.mono (w.mono (by omega)) le_rfl

theorem guide_all (hm : Measurable E) (k : ℕ) : Measurable (guide J P F E k) := by
  rcases k with _ | k
  · exact measurable_const
  · rw [guide]; split_ifs
    · exact stronglyMeasurable_condExp.measurable.mono (w.le k) le_rfl
    · exact hm

theorem vertex_meas : Measurable fun p : Ω => ofLp (Δ.v (l p)) :=
  (measurable_of_countable fun l => ofLp (Δ.v l)).comp w.lab_meas

theorem unroll_meas (hm : Measurable E) : Measurable (unroll Δ E P F l G) := by
  refine Measurable.prodMk (measurable_pi_iff.2 fun j => ?_) (measurable_pi_iff.2 fun j => ?_)
  · by_cases h : 0 < j.1 ∧ j.1 - 1 < J
    · simp only [dif_pos h]; exact w.inc_meas _
    · simp only [dif_neg h]; exact measurable_const
  · by_cases h : j.1 = 0
    · simp only [if_pos h]; exact vertex_meas Δ w
    · simp only [if_neg h]; exact (guide_all w hm _).sub (guide_all w hm _)

/-- What is recorded before an increment is known before it. -/
theorem unroll_past {k : ℕ} (hk : k < J) : Measurable[F k] fun p => ((Access.cut (k + 1) (unroll Δ E P F l G p).1, Access.cut (k + 1 + 1) (unroll Δ E P F l G p).2) : Rows r (J + 1 + 1)) := by
  refine Measurable.prodMk ((@measurable_pi_iff _ _ _ (F k) _ _).2 fun j => ?_) ((@measurable_pi_iff _ _ _ (F k) _ _).2 fun j => ?_)
  · by_cases h1 : j.1 < k + 1
    · by_cases h : 0 < j.1 ∧ j.1 - 1 < J
      · simp only [Access.cut, if_pos h1, unroll, dif_pos h]
        exact (w.known ⟨j.1 - 1, h.2⟩).mono (w.mono (by change j.1 - 1 + 1 ≤ k; omega)) le_rfl
      · simp only [Access.cut, if_pos h1, unroll, dif_neg h]; exact measurable_const
    · simp only [Access.cut, if_neg h1]; exact measurable_const
  · by_cases h1 : j.1 < k + 1 + 1
    · by_cases h : j.1 = 0
      · simp only [Access.cut, if_pos h1, unroll, if_pos h]
        exact (measurable_of_countable fun l => ofLp (Δ.v l)).comp (w.lab.mono (w.mono (Nat.zero_le k)) le_rfl)
      · simp only [Access.cut, if_pos h1, unroll, if_neg h]
        exact (measurable_fst.sub measurable_snd).comp ((guide_meas w hk (by omega : j.1 ≤ k + 1)).prodMk (guide_meas w hk (by omega : j.1 - 1 ≤ k + 1)))
    · simp only [Access.cut, if_neg h1]; exact measurable_const

omit w in
theorem unroll_fst (p : Ω) : ∑ j, (unroll Δ E P F l G p).1 j = ∑ j, G j p := by
  have h1 : (unroll Δ E P F l G p).1 0 = 0 := by simp [unroll]
  have h2 : (unroll Δ E P F l G p).1 (Fin.last (J + 1)) = 0 := by simp [unroll]
  rw [Fin.sum_univ_castSucc, h2, add_zero, Fin.sum_univ_succ]
  have h3 : (unroll Δ E P F l G p).1 (Fin.castSucc 0) = 0 := h1
  rw [h3, zero_add]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h4 : 0 < (Fin.castSucc j.succ : Fin (J + 1 + 1)).1 ∧ (Fin.castSucc j.succ : Fin (J + 1 + 1)).1 - 1 < J := by simp
  exact dif_pos h4

omit w in
/-- The later shifts add up to what is not yet predicted. -/
theorem unroll_snd (p : Ω) {i : ℕ} (hi : i ≤ J + 1) : ∑ j : Fin (J + 1 + 1), (if i < j.1 then (unroll Δ E P F l G p).2 j else 0) = E p - guide J P F E i p := by
  let V : ℕ → Fin r → ℝ := fun j => if j = 0 then ofLp (Δ.v (l p)) else guide J P F E j p - guide J P F E (j - 1) p
  have h1 : ∑ j : Fin (J + 1 + 1), (if i < j.1 then (unroll Δ E P F l G p).2 j else 0) = ∑ j ∈ Finset.range (J + 1 + 1), if i < j then V j else 0 :=
    Fin.sum_univ_eq_sum_range (fun j => if i < j then V j else 0) _
  rw [h1, ← Finset.sum_filter]
  have h2 : (Finset.range (J + 1 + 1)).filter (i < ·) = Finset.Ico (i + 1) (J + 1 + 1) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
  rw [h2, ← Finset.sum_Ico_add' V i (J + 1) 1]
  have h3 : ∑ x ∈ Finset.Ico i (J + 1), V (x + 1) = ∑ x ∈ Finset.Ico i (J + 1), (guide J P F E (x + 1) p - guide J P F E x p) :=
    Finset.sum_congr rfl fun x _ => if_neg (Nat.succ_ne_zero x)
  rw [h3, Finset.sum_Ico_sub (fun x => guide J P F E x p) hi]
  congr 1
  rw [guide, if_neg (lt_irrefl J)]

theorem unroll_indep (hm : Measurable E) (hS : Schedule J S) (j : Fin (J + 1 + 1)) :
    (P.map (unroll Δ E P F l G)).map (fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j)) =
      ((P.map (unroll Δ E P F l G)).map fun x => (Access.cut j x.1, Access.cut (j + 1) x.2)).prod (gauss (pad J S (j + 1) - pad J S j)) := by
  have hR := unroll_meas Δ w hm
  have hc : Measurable fun x : Rows r (J + 1 + 1) => ((Access.cut j x.1, Access.cut (j + 1) x.2) : Rows r (J + 1 + 1)) := by fun_prop
  have hx : Measurable fun x : Rows r (J + 1 + 1) => x.1 j := (measurable_pi_apply _).comp measurable_fst
  have hP : IsProbabilityMeasure (P.map (unroll Δ E P F l G)) := Measure.isProbabilityMeasure_map hR.aemeasurable
  by_cases h : 0 < j.1 ∧ j.1 - 1 < J
  · obtain ⟨k, hk⟩ : ∃ k, j.1 = k + 1 := ⟨j.1 - 1, by omega⟩
    have hkJ : k < J := by omega
    have e1 : (fun x : Rows r (J + 1 + 1) => x.1 j) ∘ unroll Δ E P F l G = G ⟨k, hkJ⟩ := by
      funext p
      change (unroll Δ E P F l G p).1 j = _
      have h4 : (⟨j.1 - 1, h.2⟩ : Fin J) = ⟨k, hkJ⟩ := Fin.ext (by change j.1 - 1 = k; omega)
      simp only [unroll, dif_pos h, h4]
    have hI : IndepFun (fun p => ((Access.cut j (unroll Δ E P F l G p).1, Access.cut (j + 1) (unroll Δ E P F l G p).2) : Rows r (J + 1 + 1))) (G ⟨k, hkJ⟩) P := by
      have h1 := w.new ⟨k, hkJ⟩
      have h2 := unroll_past Δ (E := E) w hkJ
      rw [← hk] at h2
      exact (indep_of_indep_of_le_right h1 h2.comap_le).symm
    have h3 := (indepFun_iff_map_prod_eq_prod_map_map (hc.comp hR).aemeasurable (w.inc_meas ⟨k, hkJ⟩).aemeasurable).1 hI
    have e2 : pad J S (j + 1) - pad J S j = S (k + 1) - S k := by
      rw [hk, pad, pad, if_neg (by omega), if_pos (by omega), if_neg (by omega), if_pos (by omega)]; rfl
    rw [Measure.map_map (hc.prodMk hx) hR, Measure.map_map hc hR, e2, ← w.inc ⟨k, hkJ⟩]
    refine Eq.trans ?_ h3
    congr 1
    funext p
    exact Prod.ext rfl (congrFun e1 p)
  · have e1 (p : Ω) : (unroll Δ E P F l G p).1 j = 0 := by simp only [unroll, dif_neg h]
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

theorem unroll_memLp (hE : MemLp E 2 P) : MemLp (unroll Δ E P F l G) 2 P := by
  refine memLp_prod_iff.2 ⟨memLp_pi_iff.2 fun j => ?_, memLp_pi_iff.2 fun j => ?_⟩
  · by_cases h : 0 < j.1 ∧ j.1 - 1 < J
    · simp only [unroll, dif_pos h]
      exact w.inc_memLp _
    · simp only [unroll, dif_neg h]; exact MemLp.zero
  · by_cases h : j.1 = 0
    · simp only [unroll, if_pos h]
      have h2 : ∀ l, ‖(ofLp (Δ.v l) : Fin r → ℝ)‖ ≤ ∑ l, ‖(ofLp (Δ.v l) : Fin r → ℝ)‖ := fun l =>
        Finset.single_le_sum (f := fun l => ‖(ofLp (Δ.v l) : Fin r → ℝ)‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ l)
      exact MemLp.of_bound (vertex_meas Δ w).aestronglyMeasurable _ (Eventually.of_forall fun p => h2 _)
    · simp only [unroll, if_neg h]
      exact (guide_memLp hE _).sub (guide_memLp hE _)

omit w in
theorem later_sum (i : ℕ) : Measurable fun x : Rows r (J + 1 + 1) => ∑ j : Fin (J + 1 + 1), if i < j.1 then x.2 j else 0 := by
  refine Finset.measurable_fun_sum _ fun j _ => ?_
  split_ifs
  · exact (measurable_pi_apply j).comp measurable_snd
  · exact measurable_const

omit w in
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

omit w in
theorem dot_meas (a : Fin r → ℝ) : Measurable fun y : Fin r → ℝ => (a ⬝ᵥ y) ^ 2 := by
  unfold dotProduct; fun_prop

theorem unroll_late (hS : Schedule J S) {e : ℝ} (he : 0 ≤ e) (hE : Slow J S P F e E)
    {i : ℕ} (hi : i < J + 1 + 1) (a : Fin r → ℝ) :
    ∫ x, (a ⬝ᵥ ∑ j : Fin (J + 1 + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂(P.map (unroll Δ E P F l G)) ≤
      a ⬝ᵥ (1 - pad J S (i + 1)) *ᵥ a + e * (a ⬝ᵥ a) := by
  have h1 : Measurable fun x : Rows r (J + 1 + 1) => (a ⬝ᵥ ∑ j : Fin (J + 1 + 1), if i < j.1 then x.2 j else 0) ^ 2 :=
    (dot_meas a).comp (later_sum i)
  rw [integral_map (unroll_meas Δ w hE.meas).aemeasurable h1.aestronglyMeasurable]
  have h2 (p : Ω) : (a ⬝ᵥ ∑ j : Fin (J + 1 + 1), if i < j.1 then (unroll Δ E P F l G p).2 j else 0) ^ 2 = (a ⬝ᵥ (E p - guide J P F E i p)) ^ 2 := by
    rw [unroll_snd Δ p (Nat.lt_succ_iff.1 hi)]
  simp_rw [h2]
  rcases i with _ | k
  · have e1 : pad J S (0 + 1) = 0 := by rw [pad, if_neg (by omega), if_pos (by omega)]; exact hS.zero
    rw [e1, sub_zero, one_mulVec]
    simpa [guide] using hE.total a
  · by_cases hk : k < J
    · have e1 : pad J S (k + 1 + 1) = S (k + 1) := by rw [pad, if_neg (by omega), if_pos (by omega)]; rfl
      rw [e1]
      simp only [guide, if_pos hk]
      exact hE.delay k hk a
    · have e1 : pad J S (k + 1 + 1) = 1 := by rw [pad, if_neg (by omega), if_neg (by omega)]
      rw [e1, sub_self, zero_mulVec, dotProduct_zero, zero_add]
      simp only [guide, if_neg hk, sub_self, dotProduct_zero]
      have : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      simpa using mul_nonneg he this

/-- **A displacement that nearly keeps to its schedule and meets the margins gives a traced law.** -/
theorem unroll_traced (hS : Schedule J S) {t u e : ℝ} (he : 0 ≤ e) (hE : Slow J S P F e E)
    (hon : ∀ p, toLp 2 (∑ j, G j p + u • E p) ∈ Δ.cone (l p) t) :
    Traced Δ t u e (J + 1) (pad J S) (P.map (unroll Δ E P F l G)) := by
  have hR := unroll_meas Δ w hE.meas
  have hname : Measurable fun x : Rows r (J + 1 + 1) => name Δ (x.2 0) := first_name Δ (J + 1)
  have h0 (p : Ω) : (unroll Δ E P F l G p).2 0 = ofLp (Δ.v (l p)) := by simp [unroll]
  refine ⟨Measure.isProbabilityMeasure_map hR.aemeasurable, pad_schedule hS, ?_, ?_, fun j => unroll_indep Δ w hE.meas hS j, fun i hi a => ?_, ?_, ?_⟩
  · rw [pad, if_neg (by omega), if_pos (by omega)]; exact hS.zero
  · exact (memLp_map_measure_iff aestronglyMeasurable_id hR.aemeasurable).2 (unroll_memLp Δ w hE.sq)
  · exact unroll_late Δ w hS he hE hi a
  · rw [Measure.map_map hname hR]
    have e1 : (fun x : Rows r (J + 1 + 1) => name Δ (x.2 0)) ∘ unroll Δ E P F l G = l := by
      funext p
      change name Δ ((unroll Δ E P F l G p).2 0) = _
      rw [h0, name_v]
    rw [e1, w.law]
  · have h1 := on_meas Δ (J := J) t u
    rw [ae_map_iff hR.aemeasurable h1]
    refine Eventually.of_forall fun p => ?_
    rw [unroll_fst, unroll_snd Δ p (Nat.zero_le _), h0, name_v]
    simpa [guide] using hon p
end
end Multi
#print axioms Multi.unroll_traced
