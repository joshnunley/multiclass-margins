import Pursuit.TreeChain
import Pursuit.TreeGrid
import Pursuit.PathCost
/-! **The recursion of a step path on a finer tree.** Steps without an increment can be left out, and a
last step of mass below one is at most the step of mass one. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
open Projection.Law (Ev Mt gau chain lm Steps Bdd)
variable {r : ℕ}

/-- **Steps without an increment can be left out.** -/
theorem chain_skip {L b : ℝ} {f : Ev r → ℝ} (hf : Law.Tame L b f) : ∀ (n m : ℕ) (F : Fin n → ℝ × Measure (Ev r)) (_ : Law.Good (List.ofFn F)) (e : Fin m → Fin n) (_ : StrictMono e)
    (_ : ∀ i, (∀ j, e j ≠ i) → (F i).2 = Measure.dirac 0), chain (List.ofFn F) f = chain (List.ofFn fun j => F (e j)) f := by
  intro n
  induction n with
  | zero =>
    intro m F _ e _ _
    rcases m with _ | m
    · rfl
    · exact (e 0).elim0
  | succ n ih =>
    intro m F g e he null
    have g' : Law.Good (List.ofFn fun i : Fin n => F i.succ) := fun t ht => g t (by rw [List.ofFn_succ]; exact List.mem_cons_of_mem _ ht)
    by_cases h : ∃ j, e j = 0
    · obtain ⟨j, hj⟩ := h
      rcases m with _ | m
      · exact j.elim0
      · have e0 : e 0 = 0 := le_antisymm (hj ▸ he.monotone (Fin.zero_le j)) (Fin.zero_le _)
        have ne (j : Fin m) : e j.succ ≠ 0 := fun h => absurd (he (Fin.succ_pos j)) (by rw [h, e0]; exact lt_irrefl _)
        have i := ih m (fun i => F i.succ) g' (fun j => (e j.succ).pred (ne j)) (fun a b hab => Fin.pred_lt_pred_iff.mpr (he (Fin.succ_lt_succ_iff.mpr hab))) fun i hi => null i.succ fun j => by
          refine Fin.cases ?_ (fun j => ?_) j
          · rw [e0]; exact (Fin.succ_ne_zero i).symm
          · intro h; exact hi j (Fin.succ_injective _ (by rw [Fin.succ_pred, h]))
        simp only [Fin.succ_pred] at i
        rw [List.ofFn_succ, List.ofFn_succ, chain, chain, i, e0]
    · have ne (j : Fin m) : e j ≠ 0 := fun q => h ⟨j, q⟩
      have i := ih m (fun i => F i.succ) g' (fun j => (e j).pred (ne j)) (fun a b hab => Fin.pred_lt_pred_iff.mpr (he hab)) fun i hi => null i.succ fun j h => hi j (Fin.succ_injective _ (by rw [Fin.succ_pred, h]))
      simp only [Fin.succ_pred] at i
      rw [List.ofFn_succ, chain, ← i, null 0 ne]
      funext x
      have c : Continuous (chain (List.ofFn fun i : Fin n => F i.succ) f) := (Law.chain_tame hf g').continuous
      have c' : Measurable fun g => chain (List.ofFn fun i : Fin n => F i.succ) f (x + g) := (c.comp (continuous_const.add continuous_id)).measurable
      rw [Law.lm_dirac _ c', add_zero]

/-- The logarithmic mean increases with the mass. -/
theorem lm_mass {X : Type} [MeasurableSpace X] {γ : Measure X} [IsProbabilityMeasure γ] {u : X → ℝ} (hu : Bdd u) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) : lm m γ u ≤ lm 1 γ u := by
  have a : 0 < ∫ g, Real.exp (m * u g) ∂γ := Law.exp_int_pos hu
  have b : 0 < ∫ g, Real.exp (u g) ∂γ := by simpa using Law.exp_int_pos (m := 1) (γ := γ) hu
  have i1 : Integrable (fun g => Real.exp (u g)) γ := by simpa using (hu.exp 1).int (γ := γ)
  have i2 : Integrable (fun g => Real.exp (u g) ^ m) γ := by
    refine ((hu.exp m).int (γ := γ)).congr (Eventually.of_forall fun g => ?_)
    simp only [← Real.exp_mul]; rw [mul_comm]
  have j : ∫ g, Real.exp (u g) ^ m ∂γ ≤ (∫ g, Real.exp (u g) ∂γ) ^ m :=
    (Real.concaveOn_rpow h0.le h1).le_map_integral (Real.continuous_rpow_const h0.le).continuousOn isClosed_Ici (Eventually.of_forall fun g => (Real.exp_pos _).le) i1 i2
  have e : ∫ g, Real.exp (u g) ^ m ∂γ = ∫ g, Real.exp (m * u g) ∂γ := integral_congr_ae (Eventually.of_forall fun g => by simp only [← Real.exp_mul]; rw [mul_comm])
  rw [e] at j
  have l := Real.log_le_log a j
  rw [Real.log_rpow b] at l
  rw [lm, lm, if_neg h0.ne', if_neg one_ne_zero, inv_one, one_mul]
  simp only [one_mul]
  rw [inv_mul_le_iff₀ h0]; exact l

/-- Conversely the difference is small for masses near one. -/
theorem lm_mass_near {X : Type} [MeasurableSpace X] {γ : Measure X} [IsProbabilityMeasure γ] {u : X → ℝ} {b : ℝ} (mu : Measurable u) (hb : ∀ g, |u g| ≤ b) {m : ℝ} (h0 : 0 < m) (h1 : m ≤ 1) :
    lm 1 γ u ≤ lm m γ u + 2 * (1 - m) * b := by
  have hu : Bdd u := ⟨mu, b, hb⟩
  have a : 0 < ∫ g, Real.exp (m * u g) ∂γ := Law.exp_int_pos hu
  have b0 : 0 < ∫ g, Real.exp (1 * u g) ∂γ := Law.exp_int_pos hu
  have c : ∫ g, Real.exp (1 * u g) ∂γ ≤ Real.exp ((1 - m) * b) * ∫ g, Real.exp (m * u g) ∂γ := by
    rw [← integral_const_mul]
    refine integral_mono (hu.exp 1).int (((hu.exp m).int).const_mul _) fun g => ?_
    simp only
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_left (abs_le.mp (hb g)).2 (sub_nonneg.mpr h1)
    linarith
  have l := Real.log_le_log b0 c
  rw [Real.log_mul (Real.exp_pos _).ne' a.ne', Real.log_exp] at l
  have d := Law.lm_bound (γ := γ) h0.le hu hb
  have e : Real.log (∫ g, Real.exp (m * u g) ∂γ) = m * lm m γ u := by
    rw [lm, if_neg h0.ne', ← mul_assoc, mul_inv_cancel₀ h0.ne', one_mul]
  have f : lm 1 γ u = Real.log (∫ g, Real.exp (1 * u g) ∂γ) := by rw [lm, if_neg one_ne_zero, inv_one, one_mul]
  rw [e] at l
  rw [f]
  have := mul_le_mul_of_nonneg_left (abs_le.mp d).1 (sub_nonneg.mpr h1)
  linarith

section match'
variable (p : Law.Path r) {K : ℕ} {s : Fin (K + 1) → ℝ} (h0 : ∀ i, 0 < s i) (hm : StrictMono s)

/-- The increment of a step path between two times. -/
theorem at_sub (p : Law.Path r) {t u : ℝ} (h : t ≤ u) : p.at' u - p.at' t = ∑ j, if t < p.s j ∧ p.s j ≤ u then p.inc j else 0 := by
  rw [Law.Path.at', Law.Path.at', ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases a : p.s j ≤ t
  · rw [if_pos (a.trans h), if_pos a, sub_self, if_neg fun q => absurd q.1 (not_lt.mpr a)]
  · by_cases b : p.s j ≤ u
    · rw [if_pos b, if_neg a, sub_zero, if_pos ⟨not_le.mp a, b⟩]
    · rw [if_neg b, if_neg a, sub_zero, if_neg fun q => b q.2]

theorem at_zero (p : Law.Path r) : p.at' 0 = p.q 0 := by
  rw [Law.Path.at', Finset.sum_eq_single 0]
  · rw [if_pos p.start.le]; rfl
  · intro j _ hj
    have : p.s 0 < p.s j := p.increasing (Fin.pos_of_ne_zero hj)
    rw [p.start] at this
    exact if_neg (not_le.mpr this)
  · simp

theorem at_last (p : Law.Path r) {t : ℝ} (h : ∀ j, p.s j ≤ t) : p.at' t = p.q (Fin.last p.l) := by
  rw [Law.Path.at', ← p.sum_inc]
  exact Finset.sum_congr rfl fun j _ => if_pos (h j)

variable {B : Fin (K + 2) → Mt r} (hB : ∀ d ≤ K + 1, trail B d = onto s p.at' d) (cov : ∀ j : Fin p.l, ∃ i : Fin K, s i.castSucc = p.s j.succ)
include h0 hm hB cov

/-- The increments on the tree are those of the path. -/
theorem jump_eq (i : Fin (K + 1)) : B i.castSucc * (B i.castSucc)ᵀ = ∑ j, if p.s j = code s i then p.inc j else 0 := by
  obtain ⟨i, hi⟩ := i
  rcases i with _ | d
  · have a := hB 0 (Nat.zero_le _)
    rw [trail_first, onto, if_pos (Nat.succ_pos K), show code s 0 = 0 from rfl, Law.Path.at'] at a
    refine a.trans (Finset.sum_congr rfl fun j _ => ?_)
    have : 0 ≤ p.s j := p.start ▸ p.increasing.monotone (Fin.zero_le j)
    exact if_congr ⟨fun q => le_antisymm q this, fun q => q.le⟩ rfl rfl
  · have e := trail_succ B (d := d) (by omega)
    rw [hB _ (by omega), hB _ (by omega), onto, onto, if_pos hi, if_pos (by omega)] at e
    have le : code s d ≤ code s (d + 1) := code_mono h0 hm (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (Nat.le_succ d)
    have f : B ⟨d + 1, by omega⟩ * (B ⟨d + 1, by omega⟩)ᵀ = p.at' (code s (d + 1)) - p.at' (code s d) := by rw [e, add_sub_cancel_left]
    change B ⟨d + 1, _⟩ * (B ⟨d + 1, _⟩)ᵀ = _
    rw [f, at_sub p le]
    refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun q => ?_, fun q => ?_⟩ rfl rfl
    · -- a jump time after the level d is one of the later levels
      refine le_antisymm q.2 ?_
      rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
      · rw [p.start] at q
        exact absurd q.1 (not_lt.mpr (code_nonneg h0 d))
      · obtain ⟨i, hi'⟩ := cov j
        have c : code s (i + 1) = p.s j.succ := by rw [← hi']; exact code_succ (s := s) i.castSucc
        rw [← c] at q ⊢
        refine code_mono h0 hm (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) ?_
        by_contra n
        have n : ¬ d + 1 ≤ (i:ℕ) + 1 := n
        exact absurd q.1 (not_lt.mpr (code_mono h0 hm (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)))
    · refine ⟨?_, q.le⟩
      rw [q]
      have a : passed s (code s d) = d := passed_code h0 hm (by omega)
      have b : passed s (code s (d + 1)) = d + 1 := passed_code h0 hm (by omega)
      refine lt_of_le_of_ne le fun q => ?_
      rw [q, b] at a; omega

/-- The last increment. -/
theorem last_jump : B (Fin.last (K + 1)) * (B (Fin.last (K + 1)))ᵀ = 1 - p.q (Fin.last p.l) := by
  have e := trail_succ B (d := K) (by omega)
  rw [hB _ le_rfl, hB _ (by omega), onto, onto, if_neg (lt_irrefl _), if_pos (Nat.lt_succ_self K)] at e
  have f : p.at' (code s K) = p.q (Fin.last p.l) := at_last p fun j => by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · rw [p.start]; exact code_nonneg h0 K
    · obtain ⟨i, hi⟩ := cov j
      have c : code s (i + 1) = p.s j.succ := by rw [← hi]; exact code_succ (s := s) i.castSucc
      rw [← c]
      exact code_mono h0 hm (Set.mem_Iic.mpr (by omega)) (Set.mem_Iic.mpr (by omega)) (by omega)
  rw [f] at e
  change B ⟨K + 1, _⟩ * (B ⟨K + 1, _⟩)ᵀ = _
  rw [e, add_sub_cancel_left]

/-- **The recursion on the tree** and the recursion of the path. -/
theorem tree_path {L b : ℝ} {f : Ev r → ℝ} (hf : Law.Tame L b f) : chain (treeSteps s B) f = chain (List.ofFn fun j => (p.s j, gau (p.inc j))) (chain [(s (Fin.last K), gau (1 - p.q (Fin.last p.l)))] f) := by
  let F : Fin (K + 1) → ℝ × Measure (Ev r) := fun i => (code s i, gau (B i.castSucc * (B i.castSucc)ᵀ))
  have split : treeSteps s B = List.ofFn F ++ [(s (Fin.last K), gau (1 - p.q (Fin.last p.l)))] := by
    have a : treeSteps s B = List.ofFn fun i : Fin (K + 2) => (code s i, gau (B i * (B i)ᵀ)) := by
      rw [List.ofFn_succ, treeSteps, rungs]
      congr 1
      congr 1
      funext i
      rw [Fin.val_succ, code_succ]
    rw [a, List.ofFn_succ', List.concat_eq_append]
    congr 1
    rw [last_jump p h0 hm hB cov, Fin.val_last, show code s (K + 1) = s (Fin.last K) from code_succ (s := s) (Fin.last K)]
  have g1 : Law.Good [(s (Fin.last K), gau (1 - p.q (Fin.last p.l)))] := fun t ht => by
    rw [List.mem_singleton] at ht; subst ht; exact ⟨(h0 _).le, inferInstance⟩
  have g2 : Law.Good (List.ofFn F) := fun t ht => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
    exact ⟨code_nonneg h0 _, inferInstance⟩
  rw [split, Law.chain_append]
  -- the place of each jump
  have place (j : Fin (p.l + 1)) : ∃ i : Fin (K + 1), code s i = p.s j := by
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j, rfl⟩
    · exact ⟨0, p.start.symm⟩
    · obtain ⟨i, hi⟩ := cov j
      exact ⟨i.succ, by rw [← hi, Fin.val_succ]; exact code_succ (s := s) i.castSucc⟩
  choose e he using place
  have em : StrictMono e := fun a b hab => by
    by_contra n
    have := code_mono h0 hm (Set.mem_Iic.mpr (show ((e b : Fin (K + 1)) : ℕ) ≤ K + 1 by omega)) (Set.mem_Iic.mpr (show ((e a : Fin (K + 1)) : ℕ) ≤ K + 1 by omega)) (Fin.le_iff_val_le_val.mp (not_lt.mp n))
    rw [he, he] at this
    exact absurd (p.increasing hab) (not_lt.mpr this)
  rw [chain_skip (Law.chain_tame hf g1) _ _ F g2 e em fun i hi => ?_]
  · congr 1
    congr 1
    funext j
    refine Prod.ext (he j) ?_
    change gau (B (e j).castSucc * (B (e j).castSucc)ᵀ) = gau (p.inc j)
    rw [jump_eq p h0 hm hB cov, he, Finset.sum_eq_single j (fun i _ hi => if_neg fun q => hi (p.increasing.injective q)) (by simp), if_pos rfl]
  · change gau (B i.castSucc * (B i.castSucc)ᵀ) = _
    rw [jump_eq p h0 hm hB cov, Finset.sum_eq_zero fun j _ => if_neg fun q => ?_, Law.gau_zero]
    refine hi j ?_
    have a : passed s (code s (e j)) = e j := passed_code h0 hm (by omega)
    have b : passed s (code s i) = i := passed_code h0 hm (by omega)
    rw [he, q, b] at a
    exact Fin.ext a.symm

/-- **The row term on a finer tree** is at most that of the path, and close to it when the last mass is
close to one. -/
theorem cell_near (h1 : ∀ i, s i < 1) {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (h : Pot Y (Fin r)) :
    cellOf ν s h (fun α l β => B l α β) ≤ ∫ y, chain p.steps (fun v : Ev r => h.f y v.ofLp) 0 ∂ν ∧
    ∫ y, chain p.steps (fun v : Ev r => h.f y v.ofLp) 0 ∂ν ≤ cellOf ν s h (fun α l β => B l α β) + 2 * (1 - s (Fin.last K)) * h.b := by
  have g (m : ℝ) (hm : 0 ≤ m) : Law.Good [(m, gau (1 - p.q (Fin.last p.l)))] := fun t ht => by
    rw [List.mem_singleton] at ht; subst ht; exact ⟨hm, inferInstance⟩
  have g2 : Law.Good (List.ofFn fun j => (p.s j, gau (p.inc j))) := fun t ht => p.steps_good t (List.mem_append_left _ ht)
  have key (y : Y) : chain (treeSteps s B) (fun v : Ev r => h.f y v.ofLp) 0 ≤ chain p.steps (fun v : Ev r => h.f y v.ofLp) 0 ∧
      chain p.steps (fun v : Ev r => h.f y v.ofLp) 0 ≤ chain (treeSteps s B) (fun v : Ev r => h.f y v.ofLp) 0 + 2 * (1 - s (Fin.last K)) * h.b := by
    have T := h.tame y
    rw [tree_path p h0 hm hB cov T, Law.Path.steps, Law.chain_append]
    have a := Law.chain_le (Law.chain_tame T (g _ (h0 (Fin.last K)).le)) (Law.chain_tame T (g 1 zero_le_one)) g2 (x := 0) (y := 0) (c := 0) fun u => by
      rw [add_zero]
      exact lm_mass (T.bdd_shift _) (h0 _) (h1 _).le
    have b := Law.chain_le (Law.chain_tame T (g 1 zero_le_one)) (Law.chain_tame T (g _ (h0 (Fin.last K)).le)) g2 (x := 0) (y := 0) (c := 2 * (1 - s (Fin.last K)) * h.b) fun u =>
      lm_mass_near (T.bdd_shift _).1 (fun _ => T.bdd _) (h0 _) (h1 _).le
    rw [add_zero] at a
    exact ⟨a, b⟩
  have jm : Measurable (Function.uncurry fun (y : Y) (v : Ev r) => h.f y v.ofLp) := by
    have a : Measurable fun q : Y × Ev r => (q.1, q.2.ofLp) := by fun_prop
    have b := h.f_meas.comp a
    simp only [Function.comp_def] at b
    exact b
  have int (l : Steps r) (hl : Law.Good l) : Integrable (fun y => chain l (fun v : Ev r => h.f y v.ofLp) 0) ν := by
    have m : Measurable fun y => chain l (fun v : Ev r => h.f y v.ofLp) 0 := (Law.chain_meas jm hl).comp (f := fun y : Y => (y, (0 : Ev r))) (by fun_prop)
    exact Integrable.of_bound m.aestronglyMeasurable h.b (Eventually.of_forall fun y => (Law.chain_tame (h.tame y) hl).bdd 0)
  have i1 := int _ (treeSteps_good h0 B)
  have i2 := int _ p.steps_good
  rw [cell_chain ν h0 h B]
  refine ⟨integral_mono i1 i2 fun y => (key y).1, ?_⟩
  have a := integral_mono i2 (i1.add (integrable_const (2 * (1 - s (Fin.last K)) * h.b))) fun y => (key y).2
  simp only [Pi.add_apply] at a
  rwa [integral_add i1 (integrable_const _), integral_const, probReal_univ, one_smul] at a
end match'
end Projection.Gibbs
#print axioms Projection.Gibbs.chain_skip
#print axioms Projection.Gibbs.tree_path
#print axioms Projection.Gibbs.lm_mass_near
#print axioms Projection.Gibbs.cell_near
