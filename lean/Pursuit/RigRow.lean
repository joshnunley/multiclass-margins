import Pursuit.RigCore
import Pursuit.RungPush
/-! **One row of an interpolating system.** In the perturbed system each row can be exchanged for its
version on the tree. This gives the comparison `Rung` for that row, where the rest of the energy has
the other rows, the linear field and all perturbations. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

section wide
variable {ι Q : Type} [Fintype ι] [Fintype Q] {k : ℕ}

/-- A direction in a larger set of marks. -/
def wide (Q : Type) (t : Coef ι k) : Coef (ι ⊕ Q) k := fun l => Sum.elim (t l) fun _ => 0

theorem wide_meet (d : ℕ) (t u : Coef ι k) : meet d (wide Q t) (wide Q u) = meet d t u := by
  simp only [meet, wide, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mul_zero, Finset.sum_const_zero, add_zero]

theorem wide_pair (t : Coef ι k) (m : Coef (ι ⊕ Q) k) : pair (wide Q t) m = pair t fun l x => m l (.inl x) := by
  simp only [pair, wide, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
end wide

/-- The spare marks for the tree version of a row. -/
def spare {M N : ℕ} {r X Q : Type} : Site M N r X ⊕ Q → Bool
  | .inl (.inr (.inr (.inr (.inl _)))) => true
  | _ => false

/-- The spare mark with a given index. -/
def seat {M N : ℕ} {r X Q : Type} (β : r) : Site M N r X ⊕ Q := .inl (.inr (.inr (.inr (.inl β))))

namespace Rig
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} (P : Rig r k) {M N : ℕ} {X : Type} [Fintype X] {Y : Type} [MeasurableSpace Y]
  {J : Type} [Fintype J] [DecidableEq J] {s : Fin k → ℝ}

/-- All extra marks of the perturbations. -/
abbrev Slots (N : ℕ) (l : J → List (Name r)) : Type := Σ j, Slot N (l j)

/-- The perturbed system. -/
def rig (X : Type) [Fintype X] (N : ℕ) (θ : ℝ) (h : Pot Y r) (E : Finset (Fin M)) (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (l : J → List (Name r)) (V : J → ℝ)
    (hV : ∀ j, 0 < V j) (hl : ∀ j, 0 < peak s (l j)) : Stir (Site M N r X ⊕ Slots N l) k Y M (St N r) J :=
  (P.core X N θ h E).stir fr_meas fr_unit h0 hm l V hV hl

variable (θ : ℝ) (h : Pot Y r) (h0 : ∀ i, 0 < s i) (hm : StrictMono s) (l : J → List (Name r)) (V : J → ℝ) (hV : ∀ j, 0 < V j) (hl : ∀ j, 0 < peak s (l j)) (x : J → ℝ)

/-- The energy of the perturbed system, as a function of all marks. -/
def tot (E : Finset (Fin M)) (y : Fin M → Y) (m : Coef (Site M N r X ⊕ Slots N l) k) (u : St N r) : ℝ :=
  P.net X θ h E y (fun i z => m i (.inl z)) (fr u) + ∑ j, x j * pair ((P.rig X N θ h E h0 hm l V hV hl).t j u) m

theorem rig_H (E : Finset (Fin M)) (z : ((Fin M → Y) × (Site M N r X ⊕ Slots N l → ℝ)) × (Fin k → Site M N r X ⊕ Slots N l → ℝ)) (u : St N r) :
    (P.rig X N θ h E h0 hm l V hV hl).H x z u = P.tot θ h h0 hm l V hV hl x E z.1.1 (Fin.cons z.1.2 z.2) u := rfl

/-- The perturbations do not see the marks of the system itself. -/
theorem rig_t_inl (E : Finset (Fin M)) (j : J) (u : St N r) (i : Fin (k + 1)) (z : Site M N r X) : (P.rig X N θ h E h0 hm l V hV hl).t j u i (.inl z) = 0 := rfl

theorem rig_t_same (E E' : Finset (Fin M)) (j : J) (u : St N r) : (P.rig X N θ h E h0 hm l V hV hl).t j u = (P.rig X N θ h E' h0 hm l V hV hl).t j u := rfl

theorem tot_congr {E : Finset (Fin M)} {y y' : Fin M → Y} {m m' : Coef (Site M N r X ⊕ Slots N l) k} (u : St N r) (hy : ∀ i ∈ E, y i = y' i)
    (h1 : ∀ i ∈ E, ∀ l a, m l (.inl (.inl (i, a))) = m' l (.inl (.inl (i, a)))) (h2 : ∀ i ∈ E, ∀ l β, m l (.inl (.inr (.inl (i, β)))) = m' l (.inl (.inr (.inl (i, β)))))
    (h3 : ∀ l p, m l (.inl (.inr (.inr (.inl p)))) = m' l (.inl (.inr (.inr (.inl p))))) (h4 : ∀ l q, m l (.inr q) = m' l (.inr q)) :
    P.tot θ h h0 hm l V hV hl x E y m u = P.tot θ h h0 hm l V hV hl x E y' m' u := by
  rw [tot, tot, P.net_congr θ h (m' := fun i z => m' i (.inl z)) (fr u) hy h1 h2 h3]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (Fintype.sum_sum_type _).trans (Eq.trans ?_ (Fintype.sum_sum_type _).symm)
  simp only [rig_t_inl, zero_mul, h4]

theorem tot_insert {E : Finset (Fin M)} {i : Fin M} (hi : i ∉ E) (y : Fin M → Y) (m : Coef (Site M N r X ⊕ Slots N l) k) (u : St N r) :
    P.tot θ h h0 hm l V hV hl x (insert i E) y m u =
      P.tot θ h h0 hm l V hV hl x E y m u + h.f (y i) fun α => pair (wide (Slots N l) (P.row X M θ (fr u) i α)) m := by
  simp only [tot, P.net_insert θ h hi, wide_pair, P.rig_t_same θ h h0 hm l V hV hl (insert i E) E]
  ring

/-- **One row of the perturbed system next to its version on the tree.** -/
def rung (E : Finset (Fin M)) (i : Fin M) (hi : i ∉ E) (C : Fin (k + 1) → Mat r) (hC : ∑ l, C l * (C l)ᵀ = 1) :
    Rung (Site M N r X ⊕ Slots N l) k (Fin M → Y) Y (St N r) r (fun z => spare z = true) where
  H y m u := P.tot θ h h0 hm l V hV hl x E y m u
  H_meas := by
    let S := P.rig X N θ h E h0 hm l V hV hl
    exact S.B_meas.add (Finset.measurable_fun_sum _ fun j _ => ((S.pair_meas j).comp (measurable_fst.snd.prodMk measurable_snd)).const_mul _)
  e := (P.rig X N θ h E h0 hm l V hV hl).a
  C := (P.rig X N θ h E h0 hm l V hV hl).K x
  C0 := (P.rig X N θ h E h0 hm l V hV hl).K0 x
  grow y m u := by
    have a := ((P.rig X N θ h E h0 hm l V hV hl).load x).grow (y, m 0) (Fin.tail m) u
    rw [rig_H, Fin.cons_self_tail] at a
    refine a.trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum, add_assoc]; rfl
  blind y m u := P.tot_congr θ h h0 hm l V hV hl x u (fun _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  a α := wide _ (ghost M N r X C α)
  t α u := wide _ (P.row X M θ (fr u) i α)
  t_meas α := by
    refine measurable_pi_lambda _ fun j => measurable_pi_lambda _ fun z => ?_
    rcases z with (z | z | z) | z
    · simp only [wide, row, Sum.elim_inl]
      split_ifs
      · exact (fr_meas _ _).const_mul _
      · exact measurable_const
      · exact measurable_const
    all_goals exact measurable_const
  D := 1
  D0 := zero_le_one
  a_le α j z := by
    refine (coef_sq_le _ j z).trans (le_of_eq ?_)
    rw [wide_meet, ghost_meet, trail_top, hC, one_apply_eq, Real.sqrt_one]
  t_le α u j z := by
    refine (coef_sq_le _ j z).trans (le_of_eq ?_)
    rw [wide_meet, row_diag, one_apply_eq, Real.sqrt_one]
  a_in α j z hz := by
    rcases z with (z | z | z | z | z) | z
    · rfl
    · rfl
    · rfl
    · exact absurd rfl hz
    · rfl
    · rfl
  t_out α u j z hz := by
    rcases z with (z | z | z | z | z) | z
    · exact absurd hz (by simp [spare])
    · exact absurd hz (by simp [spare])
    · rfl
    · rfl
    · rfl
    · rfl
  diag u α β := by rw [wide_meet, wide_meet, row_diag, ghost_meet, trail_top, hC]
  v := 1
  v_le α := by rw [wide_meet, ghost_meet, trail_top, hC, one_apply_eq]
  calm α u d ε y m u' := by
    have ne {j : Fin M} (hj : j ∈ E) : j ≠ i := fun e => hi (e ▸ hj)
    refine P.tot_congr θ h h0 hm l V hV hl x u' (fun _ _ => rfl) (fun j hj l a => ?_) (fun j hj l β => ?_) (fun l p => ?_) fun l q => ?_
    · simp [wide, row, ne hj]
    · simp [wide, row, ne hj]
    · simp [wide, row]
    · simp [wide]
  f := h.f
  f1 := h.f1
  f2 := h.f2
  f_meas := h.f_meas
  f1_meas := h.f1_meas
  f2_meas := h.f2_meas
  der1 := h.der1
  der2 := h.der2
  b := h.b
  f_le := h.f_le
  L := h.L
  L0 := h.L0
  f1_le := h.f1_le
  f2_le := h.f2_le

variable {E : Finset (Fin M)} {i : Fin M} (hi : i ∉ E) {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (y₀ : Y)

/-- The labels of the other rows. -/
abbrev others (i : Fin M) (y₀ : Y) : (Fin M → Y) → Fin M → Y := mute (· = i) fun _ => y₀

theorem rung_rest (z : ((Fin M → Y) × (Site M N r X ⊕ Slots N l → ℝ)) × (Fin k → Site M N r X ⊕ Slots N l → ℝ)) (u : St N r) :
    (P.rung (X := X) (N := N) θ h h0 hm l V hV hl x E i hi C hC).rest (others i y₀) z u = (P.rig X N θ h E h0 hm l V hV hl).H x z u := by
  rw [rig_H]
  refine P.tot_congr θ h h0 hm l V hV hl x u (fun j hj => ?_) (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl
  have : j ≠ i := fun e => hi (e ▸ hj)
  simp only [others, mute, this, if_false]

theorem rung_live (z : ((Fin M → Y) × (Site M N r X ⊕ Slots N l → ℝ)) × (Fin k → Site M N r X ⊕ Slots N l → ℝ)) (u : St N r) :
    (P.rung (X := X) (N := N) θ h h0 hm l V hV hl x E i hi C hC).live (others i y₀) (fun y => y i) z u = (P.rig X N θ h (insert i E) h0 hm l V hV hl).H x z u := by
  rw [Rung.live, P.rung_rest θ h h0 hm l V hV hl x hi hC y₀, rig_H, rig_H, P.tot_insert θ h h0 hm l V hV hl x hi]
  rfl

/-- The other labels and the label of the row are independent. -/
theorem rung_split (ν : Measure Y) [IsProbabilityMeasure ν] : ∃ (σ₁ : Measure (Fin M → Y)), IsProbabilityMeasure σ₁ ∧
    MeasurePreserving (fun y => (others i y₀ y, y i)) (Measure.pi fun _ : Fin M => ν) (σ₁.prod ν) := by
  have a := mute_split (fun j => j = i) (fun _ => y₀) fun _ : Fin M => ν
  have p : IsProbabilityMeasure ((Measure.pi fun _ : Fin M => ν).map (mute (fun j => j = i) fun _ => y₀)) := Measure.isProbabilityMeasure_map (mute_meas _ _).aemeasurable
  refine ⟨_, p, ?_⟩
  have e : MeasurePreserving (fun y : Fin M → Y => y i) ((Measure.pi fun _ : Fin M => ν).map (mute (fun j => ¬j = i) fun _ => y₀)) ν := by
    refine ⟨measurable_pi_apply i, ?_⟩
    rw [Measure.map_map (measurable_pi_apply i) (mute_meas _ _)]
    refine Eq.trans ?_ (measurePreserving_eval (fun _ : Fin M => ν) i).map_eq
    congr 1
    funext y
    simp [mute]
  have b := ((MeasurePreserving.id _).prod e).comp a
  have f : (Prod.map id (fun y : Fin M → Y => y i) ∘ fun y => (mute (fun j => j = i) (fun _ => y₀) y, mute (fun j => ¬j = i) (fun _ => y₀) y)) = fun y : Fin M → Y => (others i y₀ y, y i) := by
    funext y
    simp [others, mute]
  rw [f] at b
  exact b

theorem rung_feed (x' : Site M N r X ⊕ Slots N l → ℝ) (z : Fin k → Site M N r X ⊕ Slots N l → ℝ) :
    (P.rung (X := X) (N := N) θ h h0 hm l V hV hl x E i hi C hC).feed x' z = drive (fun α l β => C l α β) (fun β => x' (seat β)) fun i β => z i (seat β) := by
  funext α
  change pair (wide (Slots N l) (ghost M N r X C α)) (Fin.cons x' z) = pair (fun l β => C l α β) (Fin.cons (fun β => x' (seat β)) fun i β => z i (seat β))
  rw [wide_pair]
  have e (j : Fin (k + 1)) (β : r) : (Fin.cons x' z : Coef (Site M N r X ⊕ Slots N l) k) j (.inl (.inr (.inr (.inr (.inl β))))) =
      (Fin.cons (fun β => x' (seat β)) fun i β => z i (seat β) : Coef r k) j β := by
    refine Fin.cases ?_ (fun j => ?_) j <;> simp [seat]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Fintype.sum_sum_type, ghost, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero, zero_add, e]

theorem seat_inj : Function.Injective (seat : r → Site M N r X ⊕ Slots N l) := fun a b e => by simpa [seat] using e
end Rig
end Projection.Gibbs
#print axioms Projection.Gibbs.Rig.rung
#print axioms Projection.Gibbs.Rig.rung_live
#print axioms Projection.Gibbs.Rig.rung_split
#print axioms Projection.Gibbs.Rig.rung_feed
