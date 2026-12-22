import Pursuit.Loss
import Pursuit.Plan
/-! **Systems in all dimensions.** One potential and one law of the frame in each dimension, on a
sequence of trees. The mean log normalizer is compared between neighbouring numbers of rows and
between neighbouring dimensions. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Clock Projection.Clock.Bulk

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J) [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

theorem off_meas (C : Fin (k + 1) → Mat r) : Measurable (Function.uncurry fun (_ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z : Fin 2 → S.c.J × St N r) => S.off C (z 0) (z 1)) := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have snd' : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => fun i => (p.2 i).2 := measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).snd
  have mR (α β : r) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => ((fr (p.2 0).2)ᵀ * fr (p.2 1).2) α β := (two_lap α β).comp snd'
  refine Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => Measurable.abs ((S.two_dist fun d => trail C d α β).sub (((mR α β).const_mul _).add ((S.two_dist fun d => trail S.P.B d α β).const_mul _)))

theorem off_bound {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (z z' : S.c.J × St N r) : |S.off C z z'| ≤ Fintype.card r * (Fintype.card r * 2) := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have bR (α β : r) : |((fr z.2)ᵀ * fr z'.2) α β| ≤ 1 := (entry_le _ α β).trans (overlap_norm (fr_unit _) (fr_unit _))
  have key (α β : r) : |trail C (S.c.dist z.1 z'.1) α β - (Real.sin S.θ ^ 2 * ((fr z.2)ᵀ * fr z'.2) α β + Real.cos S.θ ^ 2 * trail S.P.B (S.c.dist z.1 z'.1) α β)| ≤ 2 := by
    have a : |Real.sin S.θ ^ 2 * ((fr z.2)ᵀ * fr z'.2) α β| ≤ Real.sin S.θ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_of_le_one_right (sq_nonneg _) (bR α β)
    have b : |Real.cos S.θ ^ 2 * trail S.P.B (S.c.dist z.1 z'.1) α β| ≤ Real.cos S.θ ^ 2 := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]; exact mul_le_of_le_one_right (sq_nonneg _) (trail_entry S.P.full _ α β)
    have c := trail_entry hC (S.c.dist z.1 z'.1) α β
    have d := abs_add_le (Real.sin S.θ ^ 2 * ((fr z.2)ᵀ * fr z'.2) α β) (Real.cos S.θ ^ 2 * trail S.P.B (S.c.dist z.1 z'.1) α β)
    have e := abs_sub (trail C (S.c.dist z.1 z'.1) α β) (Real.sin S.θ ^ 2 * ((fr z.2)ᵀ * fr z'.2) α β + Real.cos S.θ ^ 2 * trail S.P.B (S.c.dist z.1 z'.1) α β)
    linarith [Real.sin_sq_add_cos_sq S.θ]
  rw [off, abs_of_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)]
  refine (Finset.sum_le_sum fun α _ => Finset.sum_le_sum fun β _ => key α β).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **The distances from a path with one more row.** -/
theorem dev_insert {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (E : Finset (Fin M)) (i : Fin M) : S.dev (insert i E) C ≤ Real.exp (4 * S.h.b) * S.dev E C := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have a := (S.compare (n := 2) (S.off_meas C) (fun _ z => S.off_bound hC (z 0) (z 1)) (fun _ z => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) E i).2
  have e : (2:ℝ) * ((2:ℕ):ℝ) * S.h.b = 4 * S.h.b := by push_cast; ring
  rw [e] at a
  exact a

theorem dev_nonneg (C : Fin (k + 1) → Mat r) (E : Finset (Fin M)) : 0 ≤ S.dev E C := integral_nonneg fun _ => integral_nonneg fun _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
end Scene

/-- **The data in all dimensions.** -/
structure Floor (r : Type) [Fintype r] [DecidableEq r] (Y : Type) [MeasurableSpace Y] where
  h : Pot Y r
  ν : Measure Y
  [pν : IsProbabilityMeasure ν]
  D₀ : ℕ
  D0 : 0 < D₀
  σ : ∀ N, Measure (St (D₀ + N) r)
  [pσ : ∀ N, IsProbabilityMeasure (σ N)]
  α : ℝ
  α0 : 0 ≤ α
  k : ℕ → ℕ
  s : ∀ n, Fin (k n) → ℝ
  h0 : ∀ n i, 0 < s n i
  h1 : ∀ n i, s n i < 1
  hm : ∀ n, StrictMono (s n)
  near : Refine fun n => round (s n)
  P : ∀ n, Rig r (k n)
  hB : ∀ n, ∀ d ≤ k n, trail (P n).B d = onto (s n) (fun _ => 1) d
  hA : ∀ n, ∀ d ≤ k n, trail (P n).A d = 0

attribute [instance] Floor.pν Floor.pσ

namespace Floor
variable {r : Type} [Fintype r] [DecidableEq r] {Y : Type} [MeasurableSpace Y] (F : Floor r Y)

/-- The number of rows in a dimension. -/
def rows (N : ℕ) : ℕ := ⌊F.α * ((F.D₀ + N : ℕ) : ℝ)⌋₊
/-- Some more rows. -/
def spare : ℕ := ⌈F.α⌉₊ + 5

/-- The sizes. -/
def sizes : Sizes where
  d N := F.D₀ + N
  M N := F.rows N + F.spare
  d_pos N := Nat.add_pos_left F.D0 N
  M_pos N := Nat.add_pos_right _ (by unfold spare; omega)
  K := F.α + F.spare
  M_le N := by
    have a : ((F.rows N : ℕ) : ℝ) ≤ F.α * ((F.D₀ + N : ℕ) : ℝ) := Nat.floor_le (mul_nonneg F.α0 (Nat.cast_nonneg _))
    have b : (1:ℝ) ≤ ((F.D₀ + N : ℕ) : ℝ) := by exact_mod_cast Nat.add_pos_left F.D0 N
    have c : (F.spare : ℝ) ≤ F.spare * ((F.D₀ + N : ℕ) : ℝ) := le_mul_of_one_le_right (Nat.cast_nonneg _) b
    rw [Nat.cast_add, add_mul]; exact add_le_add a c
  grow := tendsto_atTop_mono (fun N => Nat.le_add_left N F.D₀) tendsto_id

theorem rows_le (N : ℕ) : F.rows N ≤ F.sizes.M N := Nat.le_add_right _ _

/-- The rows that are used. -/
def E (N : ℕ) : Finset (Fin (F.sizes.M N)) := front (F.rows_le N)

theorem rate : Tendsto (fun N => ((F.E N).card : ℝ) / F.sizes.d N) atTop (𝓝 F.α) := by
  have e (N : ℕ) : ((F.E N).card : ℝ) / F.sizes.d N = ((⌊F.α * ((F.D₀ + N : ℕ) : ℝ)⌋₊ : ℕ) : ℝ) / ((F.D₀ + N : ℕ) : ℝ) := by rw [E, front_card]; rfl
  simp only [e]
  have t : Tendsto (fun N : ℕ => ((F.D₀ + N : ℕ) : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp F.sizes.grow
  exact (tendsto_nat_floor_mul_div_atTop F.α0).comp t

/-- The systems as a sequence with fixed paths. -/
def plan : Plan r Empty Y where
  k := F.k
  s := F.s
  h0 := F.h0
  h1 := F.h1
  hm := F.hm
  near := F.near
  P := F.P
  z := F.sizes
  E := F.E
  α := F.α
  rate := F.rate
  h := F.h
  ν := F.ν
  σ := F.σ
  pσ := F.pσ
  β := fun _ => 1
  a := fun _ => 0
  β_path := Path.const 1
  β_mono := monotone_const
  β_right := fun _ _ => continuousWithinAt_const
  β_pos := fun _ => zero_le_one
  β_cap := fun _ => le_rfl
  a_path := Path.const 0
  a_mono := monotone_const
  a_right := fun _ _ => continuousWithinAt_const
  a_pos := fun _ => le_rfl
  K := 0
  a_le := fun _ => norm_zero.le
  hB := F.hB
  hA := F.hA

/-- One system. -/
def scene (n N : ℕ) (x : ℕ → ℝ) : Scene r (F.s n) (F.sizes.M N) (F.D₀ + N) Empty Y (Fin (N + 1)) := F.plan.scene n N (Real.pi / 2, x)

/-- **The mean log normalizer** with a number of rows, without the constant of the tree. -/
def lev (n N : ℕ) (x : ℕ → ℝ) (m : ℕ) : ℝ := if hm : m ≤ F.sizes.M N then (F.scene n N x).level (front hm) - (F.scene n N x).c.lift else 0

theorem lev_eq (n N : ℕ) (x : ℕ → ℝ) {m : ℕ} (hm : m ≤ F.sizes.M N) : F.lev n N x m = (F.scene n N x).level (front hm) - (F.scene n N x).c.lift := dif_pos hm

instance ne (N : ℕ) : Nonempty (St (F.D₀ + N) r) := (F.σ N).nonempty_of_neZero
instance ne' (N : ℕ) : Nonempty (St (F.D₀ + N + 1) r) := F.ne (N + 1)

/-- **The data of the change of dimension.** -/
def up (n N m : ℕ) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) {δ R : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 8) (R1 : 1 ≤ R) (small : Fintype.card r * R ^ 2 ≤ δ * (F.D₀ + N : ℕ))
    (hT : gauss (Fin (F.D₀ + N) × r) {G | gram G ∈ tight (F.D₀ + N) δ} ≠ 0) (hR : gauss r (cube r R) ≠ 0) (A : Fin (F.k n + 1) → Mat r) (Q : Mat r) : Raise r (F.s n) (F.D₀ + N) m (N + 1) Y where
  h := F.h
  ν := F.ν
  h0 := F.h0 n
  h1 := F.h1 n
  hm := F.hm n
  N0 := Nat.add_pos_left F.D0 N
  δ := δ
  R := R
  δ0 := δ0
  δ1 := δ1
  R1 := R1
  small := small
  hT := hT
  hR := hR
  x := x
  hx := hx
  g := F.sizes.g N
  g' := F.sizes.g (N + 1)
  g0 := (F.sizes.g_pos N).le
  gg := (F.sizes.g_pos (N + 1)).le
  A := A
  Q := Q
  σ₀ := F.σ N
  σ₁ := F.σ (N + 1)
  p₁ := F.pσ (N + 1)

variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- **The change of dimension.** -/
theorem lev_up (inv : ∀ N, Rotation.Invariant ((F.σ N).map fr)) (t : Sharp F.h) (n N : ℕ) {m : ℕ} (hm : m ≤ F.sizes.M N) (hm' : m ≤ F.sizes.M (N + 1)) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) {δ R : ℝ} (δ0 : 0 < δ) (δ1 : δ ≤ 1 / 8) (R1 : 1 ≤ R)
    (small : Fintype.card r * R ^ 2 ≤ δ * (F.D₀ + N : ℕ)) (hT : gauss (Fin (F.D₀ + N) × r) {G | gram G ∈ tight (F.D₀ + N) δ} ≠ 0) (hR : gauss r (cube r R) ≠ 0) (A : Fin (F.k n + 1) → Mat r) (Q : Mat r)
    {C : Fin (F.k n + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) {b δ' : ℝ} (b0 : 0 ≤ b) (hb : ∀ d ≤ F.k n, ∀ α β, |trail A d α β| ≤ b)
    (hδ : ∫ x, size1 (((m / (F.D₀ + N : ℕ) : ℝ)) • hatOf F.ν (F.s n) F.h (fun α l β => C l α β) (passed (F.s n) x) - trail A (passed (F.s n) x)) ∂uniform ≤ δ')
    (hQ : ∀ α β, Q α β = trail A (F.k n) α β - ((∫ x, (trail A (passed (F.s n) x) * trail C (passed (F.s n) x)) α β ∂uniform) + ∫ x, (trail C (passed (F.s n) x) * trail A (passed (F.s n) x)) α β ∂uniform) / 2) :
    F.lev n N x m + ∫ y, root (gauss r) (F.s n) (boxed r R) (lode A Q R) y ∂gauss r +
        Real.log ((gauss (Fin (F.D₀ + N) × r)).real {G | gram G ∈ tight (F.D₀ + N) δ} * (gauss r).real (cube r R)) -
        (F.up n N m hx δ0 δ1 R1 small hT hR A Q).loss (tree (F.h0 n) (F.h1 n) (F.hm n) _) t b δ' ((F.scene n N x).dev (front hm) C) ≤ F.lev n (N + 1) x m := by
  set S := F.up n N m hx δ0 δ1 R1 small hT hR A Q with hS
  let c₀ := tree (F.h0 n) (F.h1 n) (F.hm n) (Bench m (Fin (F.D₀ + N)) r (Rig.Slots (F.D₀ + N) (list r (F.s n) (N + 1))))
  let c₁ := tree (F.h0 n) (F.h1 n) (F.hm n) (Bench m (Fin (F.D₀ + N + 1)) r (Rig.Slots (F.D₀ + N + 1) (list r (F.s n) (N + 1 + 1))))
  have st := S.step (tree (F.h0 n) (F.h1 n) (F.hm n) _) c₀ c₁ (inv N) (inv (N + 1)) t hC b0 hb hδ hQ
  have e0 : F.lev n N x m = (S.small₀ c₀).level Finset.univ - c₀.lift := (F.lev_eq n N x hm).trans ((F.scene n N x).level_band hm c₀ rfl)
  have e1 : F.lev n (N + 1) x m = (S.large₁ c₁).level Finset.univ - c₁.lift := (F.lev_eq n (N + 1) x hm').trans ((F.scene n (N + 1) x).level_band hm' c₁ rfl)
  have e2 : (F.scene n N x).dev (front hm) C = (S.small₀ c₀).dev Finset.univ C := (F.scene n N x).dev_band hm c₀ rfl (F.h1 n) hC
  rw [e0, e1, e2]
  exact st

/-- **One more row.** -/
theorem lev_row (n N : ℕ) {m : ℕ} (hm : m + 1 ≤ F.sizes.M N) (x : ℕ → ℝ) {C : Fin (F.k n + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) :
    |F.lev n N x (m + 1) - F.lev n N x m - cellOf F.ν (F.s n) F.h fun α l β => C l α β| ≤ 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (F.scene n N x).dev (front hm) C)) := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have f := front_succ hm
  have a := (F.scene n N x).row_free (E := front ((Nat.le_succ m).trans hm)) f.2 hC
  rw [← f.1] at a
  rw [F.lev_eq n N x hm, F.lev_eq n N x ((Nat.le_succ m).trans hm)]
  change |(F.scene n N x).level (front hm) - ((F.scene n N x).level (front _) + cellOf F.ν (F.s n) F.h fun α l β => C l α β)| ≤ 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (F.scene n N x).dev (front hm) C)) at a
  refine (le_of_eq ?_).trans a
  congr 1
  ring

/-- **The distances from a path with one more row.** -/
theorem dev_row (n N : ℕ) {m : ℕ} (hm : m + 1 ≤ F.sizes.M N) (x : ℕ → ℝ) {C : Fin (F.k n + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) :
    (F.scene n N x).dev (front hm) C ≤ Real.exp (4 * F.h.b) * (F.scene n N x).dev (front ((Nat.le_succ m).trans hm)) C := by
  rw [(front_succ hm).1]
  exact (F.scene n N x).dev_insert hC _ _

/-- The same with several more rows. -/
theorem dev_rows (n N : ℕ) (x : ℕ → ℝ) {C : Fin (F.k n + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (j : ℕ) (hm : F.rows N + j ≤ F.sizes.M N) :
    (F.scene n N x).dev (front hm) C ≤ Real.exp (4 * F.h.b * j) * (F.scene n N x).dev (F.E N) C := by
  induction j with
  | zero => rw [Nat.cast_zero, mul_zero, Real.exp_zero, one_mul]; exact le_rfl
  | succ j ih =>
    have a := F.dev_row n N (m := F.rows N + j) hm x hC
    have b := mul_le_mul_of_nonneg_left (ih ((Nat.le_succ _).trans hm)) (Real.exp_pos (4 * F.h.b)).le
    refine a.trans (b.trans (le_of_eq ?_))
    rw [← mul_assoc, ← Real.exp_add]
    congr 2
    push_cast; ring
end Floor
end Projection.Gibbs
#print axioms Projection.Gibbs.Floor.lev_up
#print axioms Projection.Gibbs.Floor.lev_row
#print axioms Projection.Gibbs.Floor.dev_rows
