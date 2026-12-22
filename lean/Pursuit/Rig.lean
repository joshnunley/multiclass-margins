import Pursuit.RungFree
import Pursuit.Series
/-! **The interpolating systems of Section 3.** The state is a frame together with a leaf of the
tree. Each row sees the frame through a Gaussian vector of its own, turned into a Gaussian input
from the tree. There is also a linear field on the frame, with marks on the tree. This file has the
directions of the marks and their covariances. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered

/-- A bounded smooth potential of the inputs of a row. -/
structure Pot (Y : Type) [MeasurableSpace Y] (κ : Type) [Fintype κ] where
  f : Y → (κ → ℝ) → ℝ
  f1 : κ → Y → (κ → ℝ) → ℝ
  f2 : κ → κ → Y → (κ → ℝ) → ℝ
  f_meas : Measurable (Function.uncurry f)
  f1_meas : ∀ α, Measurable (Function.uncurry (f1 α))
  f2_meas : ∀ α β, Measurable (Function.uncurry (f2 α β))
  der1 : ∀ y x, HasFDerivAt (f y) (∑ α, f1 α y x • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)) x
  der2 : ∀ α y x, HasFDerivAt (f1 α y) (∑ β, f2 α β y x • (ContinuousLinearMap.proj β : (κ → ℝ) →L[ℝ] ℝ)) x
  b : ℝ
  b0 : 0 ≤ b
  f_le : ∀ y x, |f y x| ≤ b
  L : ℝ
  L0 : 0 ≤ L
  f1_le : ∀ α y x, |f1 α y x| ≤ L
  f2_le : ∀ α β y x, |f2 α β y x| ≤ L

/-- The potential is Lipschitz in each input. -/
theorem Pot.lip {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] (h : Pot Y κ) (y : Y) {x x' : κ → ℝ} {δ : ℝ} (hd : ∀ α, |x α - x' α| ≤ δ) (δ0 : 0 ≤ δ) :
    |h.f y x - h.f y x'| ≤ Fintype.card κ * h.L * δ := by
  have bd (z : κ → ℝ) : ‖∑ α, h.f1 α y z • (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)‖ ≤ Fintype.card κ * h.L := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => h.L) fun α _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul])))
    refine (norm_smul_le (h.f1 α y z) (ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)).trans ?_
    have p : ‖(ContinuousLinearMap.proj α : (κ → ℝ) →L[ℝ] ℝ)‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
      rw [one_mul]; exact norm_le_pi_norm z α
    exact (mul_le_mul (h.f1_le α y z) p (norm_nonneg _) h.L0).trans (mul_one _).le
  have a := convex_univ.norm_image_sub_le_of_norm_hasFDerivWithin_le (𝕜 := ℝ) (f := h.f y) (x := x') (y := x)
    (fun z _ => (h.der1 y z).hasFDerivWithinAt) (fun z _ => bd z) (mem_univ _) (mem_univ _)
  refine a.trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (Nat.cast_nonneg _) h.L0))
  exact (pi_norm_le_iff_of_nonneg δ0).mpr hd

/-- The marks: a Gaussian vector for each row, the tree inputs of the rows, the linear field, a
spare set for the tree version of a row, and others that are not used. -/
abbrev Site (M N : ℕ) (r X : Type) : Type := (Fin M × Fin N) ⊕ (Fin M × r) ⊕ (Fin N × r) ⊕ r ⊕ X

/-- The increments of the two paths of a system, as squares. The first path is for the rows and ends
at the identity, the second is for the linear field. -/
structure Rig (r : Type) [Fintype r] [DecidableEq r] (k : ℕ) where
  B : Fin (k + 1) → Mat r
  A : Fin (k + 1) → Mat r
  full : ∑ l, B l * (B l)ᵀ = 1

/-- The path with given increments. -/
def trail {r : Type} [Fintype r] {k : ℕ} (B : Fin (k + 1) → Mat r) (d : ℕ) : Mat r := ∑ l : Fin (k + 1), if (l:ℕ) ≤ d then B l * (B l)ᵀ else 0

section trails
variable {r : Type} [Fintype r] {k : ℕ}

theorem trail_top (B : Fin (k + 1) → Mat r) : trail B k = ∑ l, B l * (B l)ᵀ :=
  Finset.sum_congr rfl fun l _ => if_pos (Nat.lt_succ_iff.mp l.2)

theorem trail_apply (B : Fin (k + 1) → Mat r) (d : ℕ) (α β : r) : trail B d α β = ∑ l : Fin (k + 1), if (l:ℕ) ≤ d then ∑ γ, B l α γ * B l β γ else 0 := by
  rw [trail, Matrix.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [mul_apply]; rfl
  · rfl

theorem trail_flip (B : Fin (k + 1) → Mat r) (d : ℕ) : (trail B d)ᵀ = trail B d := by
  rw [trail, transpose_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · rw [transpose_mul, transpose_transpose]
  · exact transpose_zero
end trails

namespace Rig
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} (P : Rig r k) {M N : ℕ} {X : Type} [Fintype X]

/-- The direction of an input of a row, at an angle between the tree and the frame. -/
def row (X : Type) (M : ℕ) (θ : ℝ) (U : Matrix (Fin N) r ℝ) (i : Fin M) (α : r) : Coef (Site M N r X) k := fun l =>
  Sum.elim (fun p => if p.1 = i then (if (l:ℕ) = 0 then Real.sin θ * U p.2 α else 0) else 0)
    (Sum.elim (fun p => if p.1 = i then Real.cos θ * P.B l α p.2 else 0) fun _ => 0)

/-- The direction of the linear field. -/
def fld (X : Type) (M : ℕ) (θ : ℝ) (U : Matrix (Fin N) r ℝ) : Coef (Site M N r X) k := fun l =>
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun p => Real.cos θ * (√N * (U * P.A l) p.1 p.2)) fun _ => 0))

/-- The direction of an input that uses only the spare marks. -/
def ghost (M N : ℕ) (r X : Type) (C : Fin (k + 1) → Mat r) (α : r) : Coef (Site M N r X) k := fun l =>
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) (Sum.elim (fun β => C l α β) fun _ => 0)))

theorem row_meet (θ : ℝ) (U V : Matrix (Fin N) r ℝ) (i : Fin M) (α β : r) (d : ℕ) :
    meet d (P.row X M θ U i α) (P.row X M θ V i β) = Real.sin θ ^ 2 * (Uᵀ * V) α β + Real.cos θ ^ 2 * trail P.B d α β := by
  have e (l : Fin (k + 1)) : ∑ x, P.row X M θ U i α l x * P.row X M θ V i β l x =
      (if (l:ℕ) = 0 then Real.sin θ ^ 2 * (Uᵀ * V) α β else 0) + Real.cos θ ^ 2 * ∑ γ, P.B l α γ * P.B l β γ := by
    simp only [Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true]
    congr 1
    · split_ifs
      · rw [mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [transpose_apply]; ring
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  simp only [meet, e]
  have s : ∀ l : Fin (k + 1), (if (l:ℕ) ≤ d then (if (l:ℕ) = 0 then Real.sin θ ^ 2 * (Uᵀ * V) α β else 0) + Real.cos θ ^ 2 * ∑ γ, P.B l α γ * P.B l β γ else 0) =
      (if (l:ℕ) = 0 then Real.sin θ ^ 2 * (Uᵀ * V) α β else 0) + Real.cos θ ^ 2 * (if (l:ℕ) ≤ d then ∑ γ, P.B l α γ * P.B l β γ else 0) := fun l => by
    by_cases h : (l:ℕ) ≤ d
    · simp only [h, if_true]
    · have : (l:ℕ) ≠ 0 := by omega
      simp [h, this]
  rw [Finset.sum_congr rfl fun l _ => s l, Finset.sum_add_distrib, ← Finset.mul_sum, ← trail_apply]
  congr 1
  rw [Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    exact if_neg fun h => hl (Fin.ext (by simpa using h))
  · simp

theorem row_other (θ : ℝ) (U V : Matrix (Fin N) r ℝ) {i j : Fin M} (h : i ≠ j) (α β : r) (d : ℕ) : meet d (P.row X M θ U i α) (P.row X M θ V j β) = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with x | x | x <;> simp only [row, Sum.elim_inl, Sum.elim_inr, mul_zero]
    all_goals
      by_cases a : x.1 = i
      · rw [if_neg (a.trans_ne h), mul_zero]
      · rw [if_neg a, zero_mul]
  · rfl

theorem row_fld (θ : ℝ) (U V : Matrix (Fin N) r ℝ) (i : Fin M) (α : r) (d : ℕ) : meet d (P.row X M θ U i α) (P.fld X M θ V) = 0 := by
  refine Finset.sum_eq_zero fun l _ => ?_
  split_ifs
  · refine Finset.sum_eq_zero fun x _ => ?_
    rcases x with x | x | x <;> simp only [row, fld, Sum.elim_inl, Sum.elim_inr, mul_zero, zero_mul]
  · rfl

theorem trace_trail (d : ℕ) (R : Mat r) : (trail P.A d * R).trace = ∑ l : Fin (k + 1), if (l:ℕ) ≤ d then ((P.A l) * (P.A l)ᵀ * R).trace else 0 := by
  rw [trail, Finset.sum_mul, trace_sum]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp

theorem fld_meet (θ : ℝ) (U V : Matrix (Fin N) r ℝ) (d : ℕ) :
    meet d (P.fld X M θ U) (P.fld X M θ V) = Real.cos θ ^ 2 * (N * (trail P.A d * (Uᵀ * V)).trace) := by
  have e (l : Fin (k + 1)) : ∑ x, P.fld X M θ U l x * P.fld X M θ V l x = Real.cos θ ^ 2 * (N * ((P.A l) * (P.A l)ᵀ * (Uᵀ * V)).trace) := by
    simp only [Fintype.sum_sum_type, fld, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    have t : (P.A l * (P.A l)ᵀ * (Uᵀ * V)).trace = ((U * P.A l)ᵀ * (V * P.A l)).trace := by
      rw [transpose_mul, Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have n := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) N)
    rw [t, trace, Fintype.sum_prod_type, Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [diag_apply, mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [transpose_apply]
    linear_combination (Real.cos θ ^ 2 * ((U * P.A l) a γ * (V * P.A l) a γ)) * n
  simp only [meet, e]
  rw [trace_trail, Finset.mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by split_ifs <;> simp

theorem ghost_meet (C : Fin (k + 1) → Mat r) (α β : r) (d : ℕ) : meet d (ghost M N r X C α) (ghost M N r X C β) = trail C d α β := by
  rw [trail_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  split_ifs
  · simp only [Fintype.sum_sum_type, ghost, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  · rfl

/-- An input of a row, written out. -/
theorem row_pair (θ : ℝ) (U : Matrix (Fin N) r ℝ) (i : Fin M) (α : r) (m : Coef (Site M N r X) k) :
    pair (P.row X M θ U i α) m = Real.sin θ * ∑ a, U a α * m 0 (.inl (i, a)) + Real.cos θ * ∑ l, ∑ β, P.B l α β * m l (.inr (.inl (i, β))) := by
  have e (l : Fin (k + 1)) : ∑ x, P.row X M θ U i α l x * m l x =
      (if (l:ℕ) = 0 then Real.sin θ * ∑ a, U a α * m l (.inl (i, a)) else 0) + Real.cos θ * ∑ β, P.B l α β * m l (.inr (.inl (i, β))) := by
    simp only [Fintype.sum_sum_type, row, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp), Finset.sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
    simp only [if_true]
    congr 1
    · split_ifs
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring
  simp only [pair, e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_eq_single 0]
  · simp
  · intro l _ hl
    exact if_neg fun h => hl (Fin.ext (by simpa using h))
  · simp

/-- The linear field, written out. -/
theorem fld_pair (θ : ℝ) (U : Matrix (Fin N) r ℝ) (m : Coef (Site M N r X) k) :
    pair (P.fld X M θ U) m = Real.cos θ * (√N * ∑ l, ∑ a, ∑ β, (U * P.A l) a β * m l (.inr (.inr (.inl (a, β))))) := by
  simp only [pair, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [Fintype.sum_sum_type, fld, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => by ring

variable {Y : Type} [MeasurableSpace Y]

/-- **The energy** with the rows in a set `E`. -/
def net (X : Type) [Fintype X] (θ : ℝ) (h : Pot Y r) (E : Finset (Fin M)) (y : Fin M → Y) (m : Coef (Site M N r X) k) (U : Matrix (Fin N) r ℝ) : ℝ :=
  ∑ i ∈ E, h.f (y i) (fun α => pair (P.row X M θ U i α) m) + pair (P.fld X M θ U) m

theorem net_insert (θ : ℝ) (h : Pot Y r) {E : Finset (Fin M)} {i : Fin M} (hi : i ∉ E) (y : Fin M → Y) (m : Coef (Site M N r X) k) (U : Matrix (Fin N) r ℝ) :
    P.net X θ h (insert i E) y m U = P.net X θ h E y m U + h.f (y i) fun α => pair (P.row X M θ U i α) m := by
  rw [net, net, Finset.sum_insert hi]; ring

/-- The energy sees only the marks of its rows and of the linear field. -/
theorem net_congr (θ : ℝ) (h : Pot Y r) {E : Finset (Fin M)} {y y' : Fin M → Y} {m m' : Coef (Site M N r X) k} (U : Matrix (Fin N) r ℝ) (hy : ∀ i ∈ E, y i = y' i)
    (h1 : ∀ i ∈ E, ∀ l a, m l (.inl (i, a)) = m' l (.inl (i, a))) (h2 : ∀ i ∈ E, ∀ l β, m l (.inr (.inl (i, β))) = m' l (.inr (.inl (i, β))))
    (h3 : ∀ l p, m l (.inr (.inr (.inl p))) = m' l (.inr (.inr (.inl p)))) : P.net X θ h E y m U = P.net X θ h E y' m' U := by
  simp only [net, row_pair, fld_pair, h3]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [hy i hi, h1 i hi, h2 i hi]
end Rig
end Projection.Gibbs
#print axioms Projection.Gibbs.Rig.row_meet
#print axioms Projection.Gibbs.Rig.fld_meet
#print axioms Projection.Gibbs.Pot.lip
#print axioms Projection.Gibbs.Rig.net_congr
