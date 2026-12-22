import Pursuit.Climb
import Pursuit.SceneNear
import Pursuit.LanesMono
import Pursuit.SeriesTree
/-! **Averages in the array law.** The averages of a function of the overlaps of finitely many replicas
of a system are integrals over its array law. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign Projection.Ordered

/-- Averages of functions of the blocks of finitely many draws. -/
theorem Drawer.average {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P] {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] {K : Ω → Measure S} (d : Drawer P K) {blk : S → S → Block ι} (mb : Measurable (Function.uncurry blk)) {n : ℕ} {G : (Fin n × Fin n → Block ι) → ℝ} (mG : Measurable G)
    {B : ℝ} (hB : ∀ z, |G (tableau blk n z)| ≤ B) : ∫ R, G (pan n R) ∂(P.prod iid).map (d.sheet blk) = draws P K n fun _ z => G (tableau blk n z) := by
  have sm := d.sheet_meas mb
  have at2 (a b : ℕ) : Measurable fun R : Sheet (Block ι) => R a b := (measurable_pi_apply b).comp (measurable_pi_apply a)
  have panm : Measurable (pan (X := Block ι) n) := measurable_pi_lambda _ fun z => at2 _ _
  have fp : Measurable fun R : Sheet (Block ι) => G (pan n R) := mG.comp panm
  have pansheet (w : Ω × Seeds) : pan n (d.sheet blk w) = tableau blk n (d.pick n w) := by
    funext z; simp only [pan, Drawer.sheet, tableau, Fin.val_inj]; rfl
  rw [integral_map sm.aemeasurable fp.aestronglyMeasurable]
  simp only [pansheet]
  exact d.pick_integral (Φ := fun _ s => G (tableau blk n s)) ((mG.comp (tableau_meas mb n)).comp measurable_snd) (B := B) (Eventually.of_forall fun w => hB _)

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] (h1 : ∀ i, s i < 1)

/-- The array law with the rows in `E`. -/
def sheet (E : Finset (Fin M)) : ProbabilityMeasure (Sheet (Block r)) :=
  ⟨(S.sys E).arr S.c S.ρ S.ν fr S.x, ((S.sys E).arr_shape S.c S.ρ S.ν S.h0 h1 S.hm fr_meas fr_unit S.x).1⟩

theorem sheet_shape (E : Finset (Fin M)) : Shape (S.sheet h1 E : Measure (Sheet (Block r))) :=
  ((S.sys E).arr_shape S.c S.ρ S.ν S.h0 h1 S.hm fr_meas fr_unit S.x).2

/-- The blocks of replicas. -/
abbrev tab (n : ℕ) (z : Fin n → S.c.J × St N r) : Fin n × Fin n → Block r := tableau (cell S.c fr) n z

/-- **Averages are integrals over the array law.** -/
theorem sheet_av (E : Finset (Fin M)) {n : ℕ} {G : (Fin n × Fin n → Block r) → ℝ} (mG : Measurable G) {B : ℝ} (hB : ∀ z, |G (S.tab n z)| ≤ B) :
    ∫ R, G (pan n R) ∂(S.sheet h1 E : Measure (Sheet (Block r))) = S.av E n fun _ z => G (S.tab n z) :=
  (Classical.choice ((S.sys E).drawer S.c S.ρ S.ν S.x)).average (cell_meas S.c fr_meas) mG hB

theorem tab_ne {n : ℕ} (z : Fin n → S.c.J × St N r) {i j : Fin n} (h : i ≠ j) : S.tab n z (i, j) = ((fr (z i).2)ᵀ * fr (z j).2, code s (S.c.dist (z i).1 (z j).1)) := by
  rw [tab, tableau, if_neg h]; rfl

theorem tab_eq {n : ℕ} (z : Fin n → S.c.J × St N r) (i : Fin n) : S.tab n z (i, i) = (1, 1) := by rw [tab, tableau, if_pos rfl]

theorem level_code (z z' : S.c.J × St N r) : passed s (code s (S.c.dist z.1 z'.1)) = S.c.dist z.1 z'.1 := passed_code S.h0 S.hm (Stir.top_le S.c z.1 z'.1)

theorem hat_eq (C : Fin (k + 1) → Mat r) : S.hat C = hatOf S.ν s S.h (fun α l β => C l α β) := rfl
end Scene

/-- The law of the tree overlap in the array. -/
theorem Scene.sheet_age {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
    (S : Scene r s M N X Y J) [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] (h1 : ∀ i, s i < 1) (E : Finset (Fin M)) {i j : ℕ} (hij : i ≠ j) :
    (S.sheet h1 E : Measure (Sheet (Block r))).map (age i j) = Projection.Observation.uniform.map (round s) := by
  have a : (S.sheet h1 E : Measure (Sheet (Block r))).map (age 0 1) = Projection.Observation.uniform.map (round s) := (S.sys E).arr_tree S.c S.ρ S.ν S.h0 h1 S.hm fr_meas S.x
  -- a permutation that takes 0, 1 to i, j
  obtain ⟨e, h0, h1'⟩ : ∃ e : Equiv.Perm ℕ, e 0 = i ∧ e 1 = j := by
    refine ⟨(Equiv.swap 0 i) * (Equiv.swap 1 (Equiv.swap 0 i j)), ?_, ?_⟩
    · have : Equiv.swap 0 i j ≠ 0 := fun h => hij (by have := congrArg (Equiv.swap 0 i) h; simpa using this.symm)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (by decide) this.symm, Equiv.swap_apply_left]
    · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_self]
  have p := (S.sheet_shape h1 E).perm e
  have q : ((S.sheet h1 E : Measure (Sheet (Block r))).map fun R i j => R (e i) (e j)).map (age 0 1) = (S.sheet h1 E : Measure (Sheet (Block r))).map (age 0 1) := by rw [p.map_eq]
  rw [Measure.map_map (age_meas 0 1) p.measurable] at q
  rw [← a, ← q]
  congr 1
  funext R
  simp only [age, Function.comp_def, h0, h1']
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.sheet_av
#print axioms Projection.Gibbs.Scene.sheet_age
