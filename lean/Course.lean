import Recast
import Half
import Transfer
import Named
import Pursuit.FlowPlan
import Access.Limit
/-! A law of increments and shifts of single rows, in which every increment is fresh, is a plan
for paths. The first shift carries the label. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
open Access (Rows gauss Schedule)
variable {r : ℕ}

/-! ### Piecewise linear clocks -/

/-- The part of a unit step completed at a time. -/
def slide (x : ℝ) : ℝ := max 0 (min x 1)
theorem slide_nonneg (x : ℝ) : 0 ≤ slide x := le_max_left _ _
theorem slide_mono : Monotone slide := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
theorem slide_cont : Continuous slide := continuous_const.max (continuous_id.min continuous_const)
theorem slide_one {x : ℝ} (h : 1 ≤ x) : slide x = 1 := by rw [slide, min_eq_right h, max_eq_right zero_le_one]
theorem slide_zero {x : ℝ} (h : x ≤ 0) : slide x = 0 := by rw [slide, max_eq_left ((min_le_left _ _).trans h)]

/-- The clock that runs through given covariances at equal speed. -/
def lineClock (M : ℕ) (a : ℕ → Mt r) (ha : ∀ j < M, (a j).PosSemidef) (h1 : ∑ j ∈ Finset.range M, a j = 1) : Clock r where
  S s := ∑ j ∈ Finset.range M, slide (M * s - j) • a j
  root := posSemidef_sum _ fun j hj => (ha j (Finset.mem_range.mp hj)).smul (slide_nonneg _)
  last := by
    rw [← h1]
    refine Finset.sum_congr rfl fun j hj => ?_
    have h : ((j + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Finset.mem_range.mp hj
    push_cast at h
    rw [slide_one (by linarith), one_smul]
  mono s t _ h _ := by
    rw [← Finset.sum_sub_distrib]
    refine posSemidef_sum _ fun j hj => ?_
    rw [← sub_smul]
    refine (ha j (Finset.mem_range.mp hj)).smul (sub_nonneg.mpr (slide_mono ?_))
    have : (0:ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith
  cont := by
    refine Continuous.continuousOn (continuous_finsetSum _ fun j _ => ?_)
    exact (slide_cont.comp (f := fun s : ℝ => (M:ℝ) * s - j) (by fun_prop)).smul continuous_const

theorem lineClock_at {M : ℕ} (hM : 0 < M) {a : ℕ → Mt r} {ha : ∀ j < M, (a j).PosSemidef} {h1 : ∑ j ∈ Finset.range M, a j = 1} {k : ℕ} (hk : k ≤ M) :
    (lineClock M a ha h1).S ((k:ℝ) / M) = ∑ j ∈ Finset.range k, a j := by
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have e : Finset.range M = Finset.range (k + (M - k)) := by congr 1; omega
  simp only [lineClock]
  rw [e, Finset.sum_range_add]
  have h2 : ∑ x ∈ Finset.range (M - k), slide ((M:ℝ) * ((k:ℝ) / M) - ((k + x : ℕ) : ℝ)) • a (k + x) = 0 := by
    refine Finset.sum_eq_zero fun x _ => ?_
    rw [mul_div_cancel₀ _ hM'.ne', slide_zero, zero_smul]
    push_cast; have : (0:ℝ) ≤ x := Nat.cast_nonneg x
    linarith
  rw [h2, add_zero]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h : ((j + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast Finset.mem_range.mp hj
  push_cast at h
  rw [mul_div_cancel₀ _ hM'.ne', slide_one (by linarith), one_smul]

/-! ### The label of a vertex -/
section Name
variable (Δ : Simplex r)

theorem Simplex.v_inj : Function.Injective Δ.v := fun i j h => by
  by_contra hij
  have h1 := Δ.gram i i
  have h2 := Δ.gram i j
  rw [← h, h1, if_pos rfl, if_neg hij] at h2
  linarith

open Classical in
/-- The label of a vertex. -/
def name (x : Fin r → ℝ) : Fin (r + 1) := if h : ∃ l, x = ofLp (Δ.v l) then h.choose else 0

theorem name_v (l : Fin (r + 1)) : name Δ (ofLp (Δ.v l)) = l := by
  have h : ∃ j, ofLp (Δ.v l) = ofLp (Δ.v j) := ⟨l, rfl⟩
  rw [name, dif_pos h]
  exact (Δ.v_inj (ofLp_injective 2 h.choose_spec)).symm

theorem name_meas : Measurable (name Δ) := by
  have h (i : Fin (r + 1)) (hi : i ≠ 0) : name Δ ⁻¹' {i} = {ofLp (Δ.v i)} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hx => ?_, fun hx => by rw [hx, name_v]⟩
    by_cases h : ∃ j, x = ofLp (Δ.v j)
    · obtain ⟨j, rfl⟩ := h; rw [name_v] at hx; rw [hx]
    · rw [name, dif_neg h] at hx; exact absurd hx.symm hi
  refine measurable_to_countable' fun i => ?_
  by_cases hi : i = 0
  · subst hi
    have e : name Δ ⁻¹' {(0 : Fin (r + 1))} = (⋃ i ∈ (Finset.univ.erase (0 : Fin (r + 1))), name Δ ⁻¹' {i})ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
      exact ⟨fun h i hi h2 => hi (h2.symm.trans h), fun h => by_contra fun h2 => h _ h2 rfl⟩
    rw [e]
    refine (Finset.measurableSet_biUnion _ fun i hi => ?_).compl
    rw [h i (Finset.ne_of_mem_erase hi)]; exact measurableSet_singleton _
  · rw [h i hi]; exact measurableSet_singleton _
end Name

theorem die_tag : (die r).map tag = coin r := by
  have h : (coin r).map (tag ∘ lab) = coin r := by
    have h1 : tag ∘ lab =ᵐ[coin r] id := lab_ae fun i => by simp [lab_tag]
    rw [Measure.map_congr h1, Measure.map_id]
  rw [← coin_lab, Measure.map_map (measurable_of_countable _) lab_meas, h]

/-! ### Rows as records -/

/-- The laws of increments and shifts that a contradicting sequence of procedures would give. -/
structure Traced (Δ : Simplex r) (t u e : ℝ) (J : ℕ) (T : ℕ → Mt r) (ρ : Measure (Rows r (J + 1))) : Prop where
  prob : IsProbabilityMeasure ρ
  sched : Schedule (J + 1) T
  first : T 1 = 0
  sq : MemLp (fun x => x) 2 ρ
  indep : ∀ j : Fin (J + 1), ρ.map (fun x => ((Access.cut j x.1, Access.cut (j + 1) x.2), x.1 j)) =
    (ρ.map fun x => (Access.cut j x.1, Access.cut (j + 1) x.2)).prod (gauss (T (j + 1) - T j))
  late : ∀ i < J + 1, ∀ a : Fin r → ℝ, ∫ x, (a ⬝ᵥ ∑ j : Fin (J + 1), if i < j.1 then x.2 j else 0) ^ 2 ∂ρ ≤
    a ⬝ᵥ (1 - T (i + 1)) *ᵥ a + e * (a ⬝ᵥ a)
  law : ρ.map (fun x => name Δ (x.2 0)) = die r
  on : ∀ᵐ x ∂ρ, toLp 2 (∑ j, x.1 j + u • ∑ j : Fin (J + 1), if 0 < j.1 then x.2 j else 0) ∈ Δ.cone (name Δ (x.2 0)) t

section Record
variable (Δ : Simplex r) (σ : ℝ) (J : ℕ)

/-- The record of a row. -/
def rowRec (x : Rows r (J + 1)) : Rec (Ev (r + 1)) r (J + 1) :=
  (tag (name Δ (x.2 0)), fun i => σ • toLp 2 (x.1 i), fun i => if h : i.1 < J + 1 then toLp 2 (x.2 ⟨i.1, h⟩) else 0)

theorem first_name : Measurable fun x : Rows r (J + 1) => name Δ (x.2 0) :=
  (name_meas Δ).comp (f := fun x : Rows r (J + 1) => x.2 0) ((measurable_pi_apply 0).comp measurable_snd)

theorem rowRec_meas : Measurable (rowRec Δ σ J) := by
  refine Measurable.prodMk ?_ (Measurable.prodMk (measurable_pi_iff.mpr fun i => ?_) (measurable_pi_iff.mpr fun i => ?_))
  · have h : Measurable (tag (r := r)) := measurable_of_countable _
    exact h.comp (first_name Δ J)
  · exact (scale_meas σ).comp ((measurable_pi_apply i).comp measurable_fst)
  · by_cases h : i.1 < J + 1
    · simp only [dif_pos h]
      exact toLp_meas.comp ((measurable_pi_apply (⟨i.1, h⟩ : Fin (J + 1))).comp measurable_snd)
    · simp only [dif_neg h]; exact measurable_const

theorem rowRec_cut {k : ℕ} (x : Rows r (J + 1)) :
    cut k (k + 1) (rowRec Δ σ J x) = rowRec Δ σ J (Access.cut k x.1, Access.cut (k + 1) x.2) := by
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
  · show tag (name Δ (x.2 0)) = tag (name Δ (Access.cut (k + 1) x.2 0))
    have h : Access.cut (k + 1) x.2 0 = x.2 0 := if_pos (Nat.succ_pos k)
    rw [h]
  · show (if (i:ℕ) < k then σ • toLp 2 (x.1 i) else 0) = σ • toLp 2 (if i.1 < k then x.1 i else 0)
    split_ifs
    · rfl
    · simp
  · show (if (i:ℕ) < k + 1 then (if h : i.1 < J + 1 then toLp 2 (x.2 ⟨i.1, h⟩) else 0) else 0) =
      if h : i.1 < J + 1 then toLp 2 (if i.1 < k + 1 then x.2 ⟨i.1, h⟩ else 0) else 0
    split_ifs <;> simp

theorem rowRec_nz {k : ℕ} (hk : k < J + 1) (x : Rows r (J + 1)) : nz k (rowRec Δ σ J x) = σ • toLp 2 (x.1 ⟨k, hk⟩) := by
  rw [nz, dif_pos hk]; rfl

theorem rowRec_ct {k : ℕ} (hk : k < J + 1) (x : Rows r (J + 1)) : ct k (rowRec Δ σ J x) = toLp 2 (x.2 ⟨k, hk⟩) := by
  rw [ct, dif_pos (by omega)]; exact dif_pos hk

variable {Δ J} {t u e : ℝ} {T : ℕ → Mt r} {ρ : Measure (Rows r (J + 1))}

/-- **The laws of rows are plans.** -/
theorem Traced.plan (h : Traced Δ t u e J T ρ) {b : ℕ → Mt r} (hb : ∀ k < J + 1, b k = σ ^ 2 • (T (k + 1) - T k)) :
    Projection.Law.Plan b (coin r) (ρ.map (rowRec Δ σ J)) := by
  have hP := h.prob
  have hm := rowRec_meas Δ σ J
  refine ⟨Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, fun k hk => ?_⟩
  · rw [Measure.map_map measurable_fst hm]
    have e1 : Prod.fst ∘ rowRec Δ σ J = tag ∘ fun x : Rows r (J + 1) => name Δ (x.2 0) := rfl
    rw [e1, ← Measure.map_map (measurable_of_countable _) (first_name Δ J), h.law, die_tag]
  · have hc : Measurable fun x : Rows r (J + 1) => ((Access.cut k x.1, Access.cut (k + 1) x.2) : Rows r (J + 1)) := by fun_prop
    have hx : Measurable fun x : Rows r (J + 1) => x.1 ⟨k, hk⟩ := (measurable_pi_apply _).comp measurable_fst
    rw [Measure.map_map ((cut_cont k (k + 1)).measurable.prodMk (nz_cont k).measurable) hm, Measure.map_map (cut_cont k (k + 1)).measurable hm]
    have e1 : (fun z => (cut k (k + 1) z, nz k z)) ∘ rowRec Δ σ J = Prod.map (rowRec Δ σ J) (fun y : Fin r → ℝ => (σ • toLp 2 y : Ev r)) ∘
        fun x : Rows r (J + 1) => (((Access.cut k x.1, Access.cut (k + 1) x.2) : Rows r (J + 1)), x.1 ⟨k, hk⟩) := by
      funext x; exact Prod.ext (rowRec_cut Δ σ J x) (rowRec_nz Δ σ J hk x)
    have e2 : cut k (k + 1) ∘ rowRec Δ σ J = rowRec Δ σ J ∘ fun x : Rows r (J + 1) => (Access.cut k x.1, Access.cut (k + 1) x.2) :=
      funext fun x => rowRec_cut Δ σ J x
    have h1 := h.indep ⟨k, hk⟩
    simp only at h1
    rw [e1, e2, ← Measure.map_map (hm.prodMap (scale_meas σ)) (hc.prodMk hx), h1, ← Measure.map_prod_map _ _ hm (scale_meas σ), Measure.map_map hm hc]
    congr 1
    have hT : (σ • (1 : Mt r)).IsHermitian := by simp [Matrix.IsHermitian]
    have e3 : (fun x : Fin r → ℝ => (σ • toLp 2 x : Ev r)) ∘ ofLp = act (σ • (1 : Mt r)) := by
      funext x
      rw [act, map_smul, map_one]; rfl
    rw [gauss, Measure.map_map (scale_meas σ) (PiLp.continuous_ofLp 2 _).measurable, e3]
    show (gau (T (k + 1) - T k)).map _ = _
    rw [hb k hk, gau_map (h.sched.mono k hk) hT]
    congr 1
    rw [Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one, smul_smul, _root_.sq]
end Record

/-- The first steps of a process. -/
def trunc {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ] [MeasurableSpace Θ] [BorelSpace Θ]
    {N N' : ℕ} {b : ℕ → Mt r} {ρ : Measure Θ} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} (Y : Walk N b ρ μ) (h : N' ≤ N) : Walk N' b ρ μ :=
  { Y with
    g_meas := fun k hk => Y.g_meas k (hk.trans_le h)
    g_law := fun k hk => Y.g_law k (hk.trans_le h)
    g_indep := fun k hk => Y.g_indep k (hk.trans_le h) }
end Multi
#print axioms Multi.Traced.plan
