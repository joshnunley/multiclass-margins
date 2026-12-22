import Pursuit.TwoSystems
/-! **From dimension `N` to `N + 1`.** The data for the exchange of the frame of a Gaussian array and the
frame of the array with one more row, together with the perturbations in the two dimensions. The two
frames, the perturbations and their covariances satisfy the bounds that the exchange needs. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

/-- **The data in two consecutive dimensions.** -/
structure Raise (r : Type) [Fintype r] [DecidableEq r] {k : ℕ} (s : Fin k → ℝ) (N m n : ℕ) (Y : Type) [MeasurableSpace Y] where
  h : Pot Y r
  ν : Measure Y
  [pν : IsProbabilityMeasure ν]
  h0 : ∀ i, 0 < s i
  h1 : ∀ i, s i < 1
  hm : StrictMono s
  N0 : 0 < N
  δ : ℝ
  R : ℝ
  δ0 : 0 < δ
  δ1 : δ ≤ 1 / 8
  R1 : 1 ≤ R
  small : Fintype.card r * R ^ 2 ≤ δ * N
  hT : gauss (Fin N × r) {G | gram G ∈ tight N δ} ≠ 0
  hR : gauss r (cube r R) ≠ 0
  x : ℕ → ℝ
  hx : ∀ i, x i ∈ Ioc (1:ℝ) 2
  g : ℝ
  g' : ℝ
  g0 : 0 ≤ g
  gg : 0 ≤ g'
  A : Fin (k + 1) → Mat r
  Q : Mat r
  σ₀ : Measure (St N r)
  [p₀ : IsProbabilityMeasure σ₀]
  σ₁ : Measure (St (N + 1) r)
  [p₁ : IsProbabilityMeasure σ₁]

attribute [instance] Raise.pν Raise.p₀ Raise.p₁

namespace Raise
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {N m n : ℕ} {Y : Type} [MeasurableSpace Y] (S : Raise r s N m n Y)

/-- The arrays and the new coordinate. -/
abbrev T (_ : Raise r s N m n Y) : Type := (Fin N × r → ℝ) × (r → ℝ)

/-- A fixed good array. -/
def spareG : Fin N × r → ℝ := (nonempty_of_measure_ne_zero S.hT).some
theorem spareG_mem : gram S.spareG ∈ tight N S.δ := (nonempty_of_measure_ne_zero S.hT).some_mem

open Classical in
/-- The array, or the fixed good one. -/
def keep (G : Fin N × r → ℝ) : Fin N × r → ℝ := if gram G ∈ tight N S.δ then G else S.spareG

theorem keep_mem (G) : gram (S.keep G) ∈ tight N S.δ := by
  unfold keep; split_ifs with h
  · exact h
  · exact S.spareG_mem
theorem keep_in {G} (h : gram G ∈ tight N S.δ) : S.keep G = G := if_pos h

theorem good_meas : MeasurableSet {G : Fin N × r → ℝ | gram G ∈ tight N S.δ} := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  exact gram_cont.measurable (tight_closed N S.δ).measurableSet

theorem keep_meas : Measurable S.keep := by
  classical
  have h : Measurable fun G : Fin N × r → ℝ => if G ∈ {G : Fin N × r → ℝ | gram G ∈ tight N S.δ} then G else S.spareG := Measurable.ite S.good_meas measurable_id measurable_const
  convert h using 1
  funext G
  simp only [keep, mem_ofPred_eq]

/-- The arrays that are used. -/
def both (t : S.T) : (Fin N × r → ℝ) × (r → ℝ) := (S.keep t.1, snug S.R t.2)

theorem R0 : 0 ≤ S.R := zero_le_one.trans S.R1
theorem z_mem (t : S.T) (α : r) : |snug S.R t.2 α| ≤ S.R := snug_mem S.R0 t.2 α
theorem z_sq (t : S.T) : snug S.R t.2 ⬝ᵥ snug S.R t.2 ≤ Fintype.card r * S.R ^ 2 := by
  refine (Finset.sum_le_sum (g := fun _ => S.R ^ 2) fun α _ => ?_).trans (le_of_eq (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
  rw [← sq, ← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (S.z_mem t α) 2

theorem both_meas : Measurable S.both := (S.keep_meas.comp measurable_fst).prodMk (measurable_pi_lambda _ fun α => (snug_meas S.R α).comp measurable_snd)

theorem pd₀ (t : S.T) : (gram (S.keep t.1)).PosDef := tight_pos S.N0 (by linarith [S.δ1]) S.δ0 (S.keep_mem t.1)
theorem pd₁ (t : S.T) : (gram (glue (S.both t))).PosDef := by
  rw [glue_gram]
  exact tight_pos S.N0 (by linarith [S.δ1]) (by linarith [S.δ0]) (tight_more S.N0 S.δ0 (S.keep_mem t.1) (S.z_sq t) S.small)

variable [Nonempty (St N r)] [Nonempty (St (N + 1) r)]

/-- The smaller frame. -/
def bot (t : S.T) : St N r := cast (S.keep t.1)
/-- The larger frame. -/
def top (t : S.T) : St (N + 1) r := cast (glue (S.both t))

theorem bot_fr (t) : fr (S.bot t) = polarOf (S.keep t.1) := cast_fr (S.pd₀ t)
theorem top_fr (t) : fr (S.top t) = polarOf (glue (S.both t)) := cast_fr (S.pd₁ t)

section meas
variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] [MeasurableSpace (Matrix (Fin (N + 1)) r ℝ)] [BorelSpace (Matrix (Fin (N + 1)) r ℝ)]
theorem bot_meas : Measurable S.bot := cast_meas.comp (S.keep_meas.comp measurable_fst)
theorem top_meas : Measurable S.top := cast_meas.comp (glue_meas.comp S.both_meas)
end meas

theorem bot_measurable : Measurable S.bot := by
  let _ : MeasurableSpace (Matrix (Fin N) r ℝ) := borel _
  have _ : BorelSpace (Matrix (Fin N) r ℝ) := ⟨rfl⟩
  exact cast_meas.comp (S.keep_meas.comp measurable_fst)
theorem top_measurable : Measurable S.top := by
  let _ : MeasurableSpace (Matrix (Fin (N + 1)) r ℝ) := borel _
  have _ : BorelSpace (Matrix (Fin (N + 1)) r ℝ) := ⟨rfl⟩
  exact cast_meas.comp (glue_meas.comp S.both_meas)

/-- The law of the arrays. -/
def law : Measure S.T := (ProbabilityTheory.cond (gauss (Fin N × r)) {G | gram G ∈ tight N S.δ}).prod (boxed r S.R)

instance law_prob : IsProbabilityMeasure S.law := by
  have a := cond_isProbabilityMeasure S.hT
  have b := boxed_prob S.hR
  unfold law; infer_instance

/-- The perturbation in the larger dimension. -/
def pTop (t : S.T) : Coef (Rig.Slots (N + 1) (list r s (n + 1))) k := knob s (list r s (n + 1)) (wts r s S.g' (n + 1)) (fun j => S.x j) (S.top t)
/-- The perturbation in the smaller dimension. -/
def pBot (t : S.T) : Coef (Rig.Slots N (list r s n)) k := knob s (list r s n) (wts r s S.g n) (fun j => S.x j) (S.bot t)

/-- The marks of the exchange. -/
abbrev Marks (_ : Raise r s N m n Y) : Type := Bench m (Fin (N + 1) ⊕ Fin N) r (Rig.Slots (N + 1) (list r s (n + 1)) ⊕ (Rig.Slots N (list r s n) ⊕ r))

theorem knobV_nonneg {J : Type} [Fintype J] {l : J → List (Name r)} {w x : J → ℝ} (hw : ∀ j, 0 ≤ w j) (hl : ∀ j, 0 ≤ peak s (l j)) : 0 ≤ knobV s l w x :=
  Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (mul_nonneg (hw j) (hl j))

/-- **The exchange.** -/
def hoist (c : Bush (gauss S.Marks) k s) : Hoist r s m (Fin (N + 1)) (Fin N) (Rig.Slots (N + 1) (list r s (n + 1))) (Rig.Slots N (list r s n)) Y S.T where
  V t := fr (S.top t)
  U t := fr (S.bot t)
  V_meas x α := (fr_meas x α).comp S.top_measurable
  U_meas x α := (fr_meas x α).comp S.bot_measurable
  V_unit t := fr_unit _
  U_unit t := fr_unit _
  z t := snug S.R t.2
  z_meas α := (snug_meas S.R α).comp measurable_snd
  R := S.R
  z_le := S.z_mem
  pV := S.pTop
  pU := S.pBot
  pV_meas := (knob_meas s _ _ _).comp S.top_measurable
  pU_meas := (knob_meas s _ _ _).comp S.bot_measurable
  v := knobV s (list r s (n + 1)) (wts r s S.g' (n + 1)) (fun j => S.x j) + knobV s (list r s n) (wts r s S.g n) (fun j => S.x j)
  v0 := add_nonneg (knobV_nonneg (wts_nonneg S.gg) fun j => (names r s j).2.le) (knobV_nonneg (wts_nonneg S.g0) fun j => (names r s j).2.le)
  pV_le t := by
    rw [pTop, knob_size _ S.h0 S.hm (wts_nonneg S.gg)]
    exact le_add_of_nonneg_right (knobV_nonneg (wts_nonneg S.g0) fun j => (names r s j).2.le)
  pU_le t := by
    rw [pBot, knob_size _ S.h0 S.hm (wts_nonneg S.g0)]
    exact le_add_of_nonneg_left (knobV_nonneg (wts_nonneg S.gg) fun j => (names r s j).2.le)
  A := S.A
  Q := S.Q
  h := S.h
  h0 := S.h0
  c := c
  ρ := S.law
  ν := S.ν

/-- The bound for the size of the new coordinate. -/
def cc : ℝ := Fintype.card r * S.R ^ 2
theorem cc0 : 0 ≤ S.cc := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- The error of the first order formula for the overlaps. -/
def η : ℝ := 52 * S.δ * S.cc

/-- The error of the covariances of the perturbations. -/
def ε : ℝ := 8 * |S.g' - S.g| + 8 * S.g * (9 * S.cc / N) + 4 * S.g' * (1 / 2) ^ n

variable (c : Bush (gauss S.Marks) k s)

theorem near_norm (t t' : S.T) : ‖(N:ℝ) • (S.hoist c).shift t t' - firstOf ((S.hoist c).z t) ((S.hoist c).z t') ((S.hoist c).lapse t t')‖ ≤ S.η := by
  have u : ‖(polarOf (S.keep t.1))ᵀ * polarOf (S.keep t'.1)‖ ≤ 1 := by
    rw [← S.bot_fr, ← S.bot_fr]; exact overlap_norm (fr_unit _) (fr_unit _)
  have h := larger_overlap (p := S.both t) (p' := S.both t') S.N0 S.δ0 S.δ1 (S.keep_mem _) (S.keep_mem _) (S.z_sq t) (S.z_sq t') S.small u
  have e : (S.hoist c).shift t t' = (polarOf (glue (S.both t)))ᵀ * polarOf (glue (S.both t')) - (polarOf (S.keep t.1))ᵀ * polarOf (S.keep t'.1) := by
    rw [← S.top_fr, ← S.top_fr, ← S.bot_fr, ← S.bot_fr]; rfl
  have f : (S.hoist c).lapse t t' = (polarOf (S.keep t.1))ᵀ * polarOf (S.keep t'.1) := by
    rw [← S.bot_fr, ← S.bot_fr]; rfl
  rw [e, f, η, cc]
  exact h

theorem first_norm (t t' : S.T) : ‖firstOf ((S.hoist c).z t) ((S.hoist c).z t') ((S.hoist c).lapse t t')‖ ≤ 2 * S.cc := by
  have u : ‖(S.hoist c).lapse t t'‖ ≤ 1 := overlap_norm (fr_unit _) (fr_unit _)
  have a1 : ‖vecMulVec ((S.hoist c).z t) ((S.hoist c).z t')‖ ≤ S.cc := outer_norm (S.z_sq t) (S.z_sq t')
  have a2 : ‖vecMulVec ((S.hoist c).z t) ((S.hoist c).z t)‖ ≤ S.cc := outer_norm (S.z_sq t) (S.z_sq t)
  have a3 : ‖vecMulVec ((S.hoist c).z t') ((S.hoist c).z t')‖ ≤ S.cc := outer_norm (S.z_sq t') (S.z_sq t')
  have b2 : ‖(1 / 2 : ℝ) • (vecMulVec ((S.hoist c).z t) ((S.hoist c).z t) * (S.hoist c).lapse t t')‖ ≤ 1 / 2 * S.cc := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by norm_num)
    exact (mul_le_mul a2 u (norm_nonneg _) S.cc0).trans (mul_one _).le
  have b3 : ‖(1 / 2 : ℝ) • ((S.hoist c).lapse t t' * vecMulVec ((S.hoist c).z t') ((S.hoist c).z t'))‖ ≤ 1 / 2 * S.cc := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2)]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (by norm_num)
    exact (mul_le_mul u a3 (norm_nonneg _) zero_le_one).trans (one_mul _).le
  rw [firstOf]
  refine (norm_sub_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add a1 b2)) b3).trans (le_of_eq (by ring)))

theorem shift_norm (t t' : S.T) : ‖(S.hoist c).shift t t'‖ ≤ 9 * S.cc / N := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr S.N0
  have h := (norm_sub_norm_le _ _).trans (S.near_norm c t t')
  have f := S.first_norm c t t'
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos N0] at h
  rw [le_div_iff₀ N0]
  have e : S.η ≤ 7 * S.cc := by
    rw [η]; nlinarith [S.cc0, S.δ1]
  linarith

/-- **The hypotheses of the exchange.** -/
theorem near {b : ℝ} (hb : ∀ d ≤ k, ∀ α β, |trail S.A d α β| ≤ b) : (S.hoist c).Near N S.η S.ε b where
  N0 := Nat.cast_pos.mpr S.N0
  near t t' α β := by
    have h := (entry_le _ α β).trans (S.near_norm c t t')
    exact h
  drag d t t' := by
    have key (e : ℕ) (he : e ≤ k) : |(S.hoist c).drag e t t'| ≤ S.ε := by
      refine (knob_drag (n := n) S.h0 S.h1 S.hm S.hx S.g0 S.gg (S.bot t) (S.bot t') (S.top t) (S.top t') he).trans ?_
      have q := mul_le_mul_of_nonneg_left (S.shift_norm c t t') (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) S.g0)
      rw [ε]
      exact add_le_add (add_le_add le_rfl q) le_rfl
    rcases le_total d k with h | h
    · exact key d h
    · have e {Z : Type} [Fintype Z] (t u : Coef Z k) : meet d t u = meet k t u := Finset.sum_congr rfl fun l _ => by
        rw [if_pos ((Nat.lt_succ_iff.mp l.2).trans h), if_pos (Nat.lt_succ_iff.mp l.2)]
      have := key k le_rfl
      rw [Hoist.drag] at this ⊢
      rwa [e, e]
  path := hb
end Raise
end Projection.Gibbs
#print axioms Projection.Gibbs.Raise.near
