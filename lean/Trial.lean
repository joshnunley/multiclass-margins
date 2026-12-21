import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A trial is one schedule and price. Its charges are normalized norms.
The sets need not attain their infima. -/
noncomputable section
namespace Multi

structure Trial where
  costs : ℝ → Set ℝ
  feasible : ∀ t, (costs t).Nonempty
  nonneg : ∀ t, ∀ a ∈ costs t, 0 ≤ a
  weaken : ∀ x y, x ≤ y → costs y ⊆ costs x
  move : ∀ x y, x ≤ y → ∀ a ∈ costs x, ∃ b ∈ costs y, b ≤ a + (y-x)
  blend : ∀ x y q, 0 ≤ q → q ≤ 1 → ∀ a ∈ costs x, ∀ b ∈ costs y,
    ∃ z ∈ costs ((1-q)*x+q*y), z ≤ (1-q)*a + q*b

namespace Trial
variable (T : Trial)

def price (t : ℝ) := sInf (T.costs t)

theorem lower {a t : ℝ} (h : ∀ x ∈ T.costs t, a ≤ x) : a ≤ T.price t :=
  le_csInf (T.feasible t) h

theorem entry {a t : ℝ} (h : a ∈ T.costs t) : T.price t ≤ a :=
  csInf_le ⟨0,T.nonneg t⟩ h

theorem approx (t : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ a ∈ T.costs t, a < T.price t + ε :=
  exists_lt_of_csInf_lt (T.feasible t) (lt_add_of_pos_right _ he)

theorem monotone : Monotone T.price := by
  intro x y hxy
  exact T.lower fun _ ha => T.entry (T.weaken x y hxy ha)

theorem shift (x y : ℝ) (h : x ≤ y) : T.price y ≤ T.price x + (y-x) := by
  apply sub_le_iff_le_add.mp
  apply T.lower
  intro a ha
  obtain ⟨b,hb,hb'⟩ := T.move x y h a ha
  exact sub_le_iff_le_add.mpr ((T.entry hb).trans hb')

theorem convex (x y q : ℝ) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    T.price ((1-q)*x+q*y) ≤ (1-q)*T.price x+q*T.price y := by
  apply le_of_forall_pos_lt_add
  intro ε he
  obtain ⟨a,ha,ea⟩ := T.approx x (half_pos he)
  obtain ⟨b,hb,eb⟩ := T.approx y (half_pos he)
  obtain ⟨z,hz,ez⟩ := T.blend x y q hq hq1 a ha b hb
  linarith [T.entry hz, mul_le_mul_of_nonneg_left ea.le (sub_nonneg.mpr hq1),
    mul_le_mul_of_nonneg_left eb.le hq]

/-- Squaring the normalized norm infimum gives exactly the cost infimum. -/
theorem squared (t : ℝ) : T.price t ^ 2 = sInf ((fun x : ℝ => x^2) '' T.costs t) := by
  have hp : 0 ≤ T.price t := T.lower (T.nonneg t)
  have h := (T.feasible t).image (fun x : ℝ => x^2)
  apply le_antisymm
  · apply le_csInf h
    rintro _ ⟨x,hx,rfl⟩
    exact pow_le_pow_left₀ hp (T.entry hx) _
  · let a := sInf ((fun x : ℝ => x^2) '' T.costs t)
    have bound : ∀ x ∈ T.costs t, a ≤ x^2 := by
      intro x hx
      exact csInf_le ⟨0,by rintro _ ⟨y,_,rfl⟩; exact sq_nonneg y⟩ ⟨x,hx,rfl⟩
    have hs : Real.sqrt a ≤ T.price t :=
      T.lower fun x hx => Real.sqrt_le_iff.mpr ⟨T.nonneg _ _ hx,bound x hx⟩
    exact (Real.sqrt_le_iff.mp hs).2

end Trial
end Multi

#print axioms Multi.Trial.entry
#print axioms Multi.Trial.lower
#print axioms Multi.Trial.approx
#print axioms Multi.Trial.monotone
#print axioms Multi.Trial.shift
#print axioms Multi.Trial.convex
#print axioms Multi.Trial.squared
