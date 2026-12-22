import Pursuit.PointCounts
import Mathlib.MeasureTheory.Constructions.Polish.Basic
/-! Recover the entire strictly ranked marked sequence from a countable
family of counts above rational log-weight thresholds. -/
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {Ω Ω' E I A : Type} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace E]
  {μ : Measure Ω} {μ' : Measure Ω'} {ν : Measure E} {p : Ω → ℕ → E} {q : Ω' → ℕ → E}

theorem PPP.all_counts [IsFiniteMeasure μ] (h : PPP μ ν p) (k : PPP μ' ν q)
    (t : I → Set E) (ht : ∀ i, MeasurableSet (t i)) (hf : ∀ i, ν (t i) ≠ ∞) :
    μ.map (fun w => counts t (p w)) = μ'.map (fun w => counts t (q w)) := by
  let a := μ.map (fun w => counts t (p w))
  let b := μ'.map (fun w => counts t (q w))
  let D (u : Finset I) := a.map (u.restrict (π:=fun _ => ℝ≥0∞))
  have ha : IsProjectiveLimit (α:=fun _ : I => ℝ≥0∞) a D := fun _ => rfl
  have hb : IsProjectiveLimit (α:=fun _ : I => ℝ≥0∞) b D := by
    intro u
    have hp : Measurable (fun w => counts t (p w)) :=
      measurable_pi_lambda _ fun i => count_meas h.meas (ht i)
    have hq : Measurable (fun w => counts t (q w)) :=
      measurable_pi_lambda _ fun i => count_meas k.meas (ht i)
    unfold D a b
    rw [Measure.map_map u.measurable_restrict hp,Measure.map_map u.measurable_restrict hq]
    exact (h.joint k (fun i : u => t i) (fun i => ht i) (fun i => hf i)).symm
  exact ha.unique hb

def ranked (A : Type) := {p : ℕ → A × ℝ | StrictAnti fun i => (p i).2}

def cut (S : Set A) (r : ℝ) := S ×ˢ Ioi r

lemma at_least {y : ℕ → A × ℝ} (hy : y ∈ ranked A)
    {i : ℕ} {r : ℝ} (hr : r < (y i).2) :
    (↑(i+1:ℕ) : ℝ≥0∞) ≤ count y (cut univ r) := by
  have ht (j : ℕ) (hj : j ∈ Finset.range (i+1)) : y j ∈ cut univ r :=
    ⟨mem_univ _,hr.trans_le (StrictAnti.antitone hy (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))⟩
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range (i+1)))
  rw [Finset.sum_congr rfl (fun j hj => indicator_of_mem (ht j hj) (fun _ => (1:ℝ≥0∞)))]
  simp

lemma at_most {y : ℕ → A × ℝ} (hy : y ∈ ranked A)
    {i : ℕ} {r : ℝ} (hr : (y i).2 < r) :
    count y (cut univ r) ≤ (i : ℝ≥0∞) := by
  unfold count
  rw [tsum_eq_sum (s:=Finset.range i) (fun j hj =>
    indicator_of_notMem (fun h : y j ∈ cut (univ : Set A) r =>
      (not_lt.mpr ((StrictAnti.antitone hy (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj))).trans
        hr.le)) h.2) _)]
  refine (Finset.sum_le_sum (g:=fun _ => (1:ℝ≥0∞)) (fun j _ => by
    simp only [indicator]; split <;> simp)).trans ?_
  simp

lemma rank_le {y z : ℕ → A × ℝ} (hy : y ∈ ranked A) (hz : z ∈ ranked A)
    (he : ∀ r : ℚ, count y (cut univ r) = count z (cut univ r)) (i : ℕ) :
    (y i).2 ≤ (z i).2 := by
  by_contra! ht
  obtain ⟨r,a,b⟩ := exists_rat_btwn ht
  have c := (at_least hy b).trans ((he r).le.trans (at_most hz a))
  exact (Nat.not_succ_le_self i) (by exact_mod_cast c)

lemma prefix_count {y : ℕ → A × ℝ} (hy : y ∈ ranked A)
    {i : ℕ} {r : ℝ} (h1 : (y (i+1)).2 < r) (h2 : r < (y i).2) (S : Set A) :
    count y (cut S r) = ∑ j ∈ Finset.range (i+1),
      S.indicator (fun _ => (1:ℝ≥0∞)) (y j).1 := by
  unfold count
  rw [tsum_eq_sum (s:=Finset.range (i+1)) (fun j hj =>
    indicator_of_notMem (fun h : y j ∈ cut S r =>
      (not_lt.mpr ((StrictAnti.antitone hy (Nat.le_of_not_lt (mt Finset.mem_range.mpr hj))).trans
        h1.le)) h.2) _)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h := h2.trans_le (StrictAnti.antitone hy (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  have hh : (y j ∈ cut S r) ↔ (y j).1 ∈ S := ⟨fun ht => ht.1,fun ht => ⟨ht,h⟩⟩
  by_cases ht : (y j).1 ∈ S
  · rw [indicator_of_mem (hh.mpr ht),indicator_of_mem ht]
  · rw [indicator_of_notMem (mt hh.mp ht),indicator_of_notMem ht]

lemma recovered {y z : ℕ → A × ℝ} (hy : y ∈ ranked A) (hz : z ∈ ranked A)
    (S : ℕ → Set A) (hs : ∀ a b, (∀ n, a ∈ S n ↔ b ∈ S n) → a = b)
    (he : ∀ r : ℚ, count y (cut univ r) = count z (cut univ r))
    (hc : ∀ n (r : ℚ), count y (cut (S n) r) = count z (cut (S n) r)) : y = z := by
  have hw (i : ℕ) := le_antisymm (rank_le hy hz he i)
    (rank_le hz hy (fun r => (he r).symm) i)
  funext i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    refine Prod.ext (hs _ _ fun n => ?_) (hw i)
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (hy (Nat.lt_succ_self i))
    have h := hc n r
    rw [prefix_count hy hr hr',prefix_count hz (by rw [← hw]; exact hr)
      (by rw [← hw]; exact hr'),Finset.sum_range_succ,Finset.sum_range_succ] at h
    have e := Finset.sum_congr (s₁:=Finset.range i) rfl (fun j hj =>
      congrArg (fun x : A × ℝ => (S n).indicator (fun _ => (1:ℝ≥0∞)) x.1)
        (ih j (Finset.mem_range.mp hj)))
    rw [e] at h
    have hf : (∑ j ∈ Finset.range i, (S n).indicator (fun _ => (1:ℝ≥0∞)) (z j).1) ≠ ∞ := by
      apply ENNReal.sum_ne_top.mpr
      intro j _
      simp only [indicator]
      split <;> simp
    have hi := ENNReal.add_right_inj hf |>.mp h
    by_cases h₁ : (y i).1 ∈ S n <;> by_cases h₂ : (z i).1 ∈ S n <;>
      simp [indicator,h₁,h₂] at hi ⊢

end Projection.Cascade
#print axioms Projection.Cascade.PPP.all_counts
#print axioms Projection.Cascade.recovered
