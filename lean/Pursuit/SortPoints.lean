import Pursuit.BranchLog
import Mathlib.Data.Nat.Nth
open MeasureTheory Filter Set
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {A : Type}
def above (x : ℕ → A × ℝ) (r : ℝ) := {j | r < (x j).2}

theorem tail_card (x : ℕ → A × ℝ) (r : ℝ) :
    count x (cut univ r) = Measure.count (above x r) := by
  rw [← lintegral_indicator_one (μ:=Measure.count) (Set.to_countable (above x r)).measurableSet,
    lintegral_count]
  apply tsum_congr
  intro j
  by_cases h : j ∈ above x r
  · rw [indicator_of_mem h,indicator_of_mem (show x j ∈ cut univ r from ⟨mem_univ _,h⟩)]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (show x j ∉ cut univ r from fun h' => h h'.2)]

def full (u : ℚ → ℝ≥0∞) : Prop :=
  (∀ q, u q < ∞) ∧ ∀ n : ℕ, ∃ q, u q = ↑(n+1 : ℕ)

theorem full_meas : MeasurableSet {u | full u} := by
  rw [show {u | full u} = (⋂ q, {u : ℚ → ℝ≥0∞ | u q < ∞}) ∩
      ⋂ n : ℕ, ⋃ q, {u : ℚ → ℝ≥0∞ | u q = ↑(n+1 : ℕ)} by ext; simp [full]]
  exact (MeasurableSet.iInter (fun q => measurableSet_lt (measurable_pi_apply q)
    measurable_const)).inter (MeasurableSet.iInter (fun _ =>
      MeasurableSet.iUnion (fun q => measurableSet_eq_fun (measurable_pi_apply q) measurable_const)))

def tails (x : ℕ → A × ℝ) (q : ℚ) := count x (cut univ q)
theorem full_old {x : ℕ → A × ℝ} (hr : x ∈ ranked A) (hp : 0 < mass (logs x)) :
    full (tails x) := by
  constructor
  · intro q
    have h : Summable (fun j => Real.exp ((x j).2)) := by
      by_contra h
      exact hp.ne' (tsum_eq_zero_of_not_summable h)
    obtain ⟨n,hn⟩ := eventually_atTop.1 (h.tendsto_atTop_zero.eventually
      (gt_mem_nhds (Real.exp_pos (q:ℝ))))
    rw [tails,tail_card,Measure.count_apply_lt_top]
    apply (finite_Iio n).subset
    intro j hj
    exact lt_of_not_ge fun h' => (Real.exp_lt_exp.mpr (show (q:ℝ) < (x j).2 from hj)).asymm
      (hn j h')
  · intro n
    obtain ⟨r,h₁,h₂⟩ := exists_rat_btwn (hr (Nat.lt_succ_self n))
    exact ⟨r,le_antisymm (at_most hr h₁) (at_least hr h₂)⟩

theorem sortable {x : ℕ → A × ℝ} (h : full (tails x)) :
    ∃ e : Equiv.Perm ℕ, (fun j => x (e j)) ∈ ranked A := by
  classical
  have hf (r : ℝ) : (above x r).Finite := by
    obtain ⟨q,hq⟩ := exists_rat_lt r
    have ht := h.1 q
    rw [tails,tail_card,Measure.count_apply_lt_top] at ht
    exact ht.subset (fun _ he => hq.trans he)
  let R (i : ℕ) := (above x (x i).2).ncard
  have hd {i j : ℕ} (hij : (x i).2 < (x j).2) : R j < R i :=
    ncard_lt_ncard ⟨fun _ he => hij.trans he,fun he => (lt_irrefl (x j).2) (he hij)⟩ (hf _)
  have hu : Function.Injective (fun i => (x i).2) := by
    intro i j he
    change (x i).2 = (x j).2 at he
    by_contra hij
    obtain ⟨q,hq⟩ := h.2 (R i)
    rw [tails,tail_card,Measure.count_apply_finite _ (hf _),← ncard_eq_toFinset_card _ (hf _)] at hq
    have hn : (above x q).ncard = R i + 1 := by exact_mod_cast hq
    by_cases h' : (q:ℝ) < (x i).2
    · have hs : insert j (insert i (above x (x i).2)) ⊆ above x q := by
        apply insert_subset (show j ∈ above x q from h'.trans_eq he)
        exact insert_subset h' (fun _ hx => h'.trans hx)
      have hl := ncard_le_ncard hs (hf _)
      rw [ncard_insert_of_notMem (by simp [above,he,Ne.symm hij]) ((hf _).insert _),
        ncard_insert_of_notMem (by simp [above]) (hf _)] at hl
      change R i + 1 + 1 ≤ _ at hl
      omega
    · have hl : (above x q).ncard ≤ R i :=
        ncard_le_ncard (fun _ hx => (le_of_not_gt h').trans_lt hx) (hf _)
      omega
  have hi : Function.Injective R := by
    intro i j he
    apply hu
    apply le_antisymm
    · exact le_of_not_gt fun h' => (hd h').ne he
    · exact le_of_not_gt fun h' => (hd h').ne he.symm
  let P (n : ℕ) := n ∈ range R
  have hP : (Set.ofPred P).Infinite := infinite_range_of_injective hi
  let phi (n) : range R := ⟨Nat.nth P n,Nat.nth_mem_of_infinite hP n⟩
  have hφ : Function.Bijective phi := by
    refine ⟨fun i j h' => (Nat.nth_strictMono hP).injective (congrArg Subtype.val h'),?_⟩
    intro z
    exact ⟨Nat.count P z.val,Subtype.ext (Nat.nth_count (p:=P) z.property)⟩
  let e := (Equiv.ofBijective phi hφ).trans (Equiv.ofInjective R hi).symm
  have he (n) : R (e n) = Nat.nth P n :=
    congrArg Subtype.val ((Equiv.ofInjective R hi).apply_symm_apply (phi n))
  refine ⟨e,?_⟩
  intro i j hij
  have ha : R (e i) < R (e j) := by rw [he,he]; exact Nat.nth_strictMono hP hij
  apply lt_of_not_ge
  intro hh
  exact (not_le.mpr ha) (ncard_le_ncard (fun _ hx => hh.trans_lt hx) (hf _))
end Projection.Cascade
#print axioms Projection.Cascade.full_old
#print axioms Projection.Cascade.sortable
