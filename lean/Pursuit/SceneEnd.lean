import Pursuit.FieldLimit
import Pursuit.SceneSeries
/-! **The end of the interpolation where the rows are separate.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Pressure Projection.Pressure.Direct Projection.Clock.Bulk

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

/-- The rows are separate, so each adds the same amount. -/
theorem level_rows (hθ : S.θ = 0) (E : Finset (Fin M)) : S.level E = S.level ∅ + E.card * cellOf S.ν s S.h fun α l β => S.P.B l α β := by
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  induction E using Finset.induction_on with
  | empty => simp
  | insert i E hi ih =>
    have a := S.row_free hi S.P.full
    have z (z z' : S.c.J × St N r) : S.off S.P.B z z' = 0 := by
      refine Finset.sum_eq_zero fun α _ => Finset.sum_eq_zero fun β _ => ?_
      rw [hθ]; simp
    have d : S.dev (insert i E) S.P.B = 0 := by simp [dev, z, av, draws]
    rw [d, mul_zero, mul_zero, mul_zero] at a
    have b := abs_nonpos_iff.mp a
    rw [sub_eq_zero.mp b, ih, Finset.card_insert_of_notMem hi]
    push_cast; ring

/-- The place of a mark of the linear field. -/
def slot (q : Fin N × r) : S.Marks := .inl (.inr (.inr (.inl q)))

theorem slot_inj : Function.Injective S.slot := fun p q h => by
  simpa [slot] using h

theorem pool_empty (hθ : S.θ = 0) (hx : S.x = 0) (z : ((Fin M → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) :
    pool S.ρ ((S.sys ∅).H S.x) z = pool S.ρ (fun z (u : St N r) => pair (beam S.P.A u) (Fin.cons z.1 z.2)) ((fun q => z.1.2 (S.slot q)), fun j q => z.2 j (S.slot q)) := by
  unfold pool
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  refine congrArg Real.exp ?_
  change S.P.net X S.θ S.h ∅ z.1.1 (fun i w => (Fin.cons z.1.2 z.2 : Coef S.Marks k) i (.inl w)) (fr u) + ∑ j, S.x j * _ = _
  simp only [hx, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Rig.net, Finset.sum_empty, zero_add, Rig.fld_pair, hθ, Real.cos_zero, one_mul]
  simp only [pair, beam, Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun β _ => ?_
  refine Fin.cases ?_ (fun j => ?_) l
  · simp only [Fin.cons_zero, slot]; ring
  · simp only [Fin.cons_succ, slot]; ring

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

/-- **The part of the linear field.** -/
theorem level_empty (hθ : S.θ = 0) (hx : S.x = 0) :
    S.level ∅ = ∫ y, root (gauss (Fin N × r)) s S.ρ (fun z (u : St N r) => pair (beam S.P.A u) (Fin.cons z.1 z.2)) y ∂gauss (Fin N × r) + S.c.lift := by
  have m := (S.c.press_mean (ρ := S.ρ) (σ := Stir.site M S.Marks S.ν) (mass1_light (ι := S.Marks) ((S.sys ∅).K0 S.x)) S.h0 ((S.sys ∅).load S.x) ((S.sys ∅).a_int S.ν _)).2
  change ∫ ω, S.c.press S.ρ ((S.sys ∅).H S.x) ω ∂(Stir.site M S.Marks S.ν).prod S.c.μ = _
  rw [m]
  congr 1
  obtain ⟨K, K0, ld⟩ := beam_load (N := N) S.P.A
  have li := mass1_light (ι := Fin N × r) K0
  have hπ : MeasurePreserving (fun x : S.Marks → ℝ => fun q => x (S.slot q)) (gauss S.Marks) (gauss (Fin N × r)) := draw_sub (μ := gaussianReal 0 1) S.slot_inj
  have T := ld.tame (ρ := S.ρ)
  have mu : Measurable fun p : (Fin M → Y) × (S.Marks → ℝ) => fun q => p.2 (S.slot q) := hπ.measurable.comp measurable_snd
  have v : root (gauss S.Marks) s S.ρ ((S.sys ∅).H S.x) = fun p => root (gauss (Fin N × r)) s S.ρ (fun z (u : St N r) => pair (beam S.P.A u) (Fin.cons z.1 z.2)) fun q => p.2 (S.slot q) := by
    have e : pool S.ρ ((S.sys ∅).H S.x) = fun z : ((Fin M → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ) => pool S.ρ (fun z (u : St N r) => pair (beam S.P.A u) (Fin.cons z.1 z.2)) ((fun q => z.1.2 (S.slot q)), fun j q => z.2 j (S.slot q)) :=
      funext fun z => S.pool_empty hθ hx z
    have t := T.par mu
    rw [root, e]
    have c := value_comp li hπ k s S.h0 t
    refine c.trans ?_
    exact value_par (gauss (Fin N × r)) k s (pool S.ρ fun z (u : St N r) => pair (beam S.P.A u) (Fin.cons z.1 z.2)) fun p : (Fin M → Y) × (S.Marks → ℝ) => fun q => p.2 (S.slot q)
  obtain ⟨C, hC⟩ := value_ok li k s S.h0
  have mv : Measurable (root (gauss (Fin N × r)) s S.ρ fun z (u : St N r) => pair (beam S.P.A u) (Fin.cons z.1 z.2)) := (hC T).1
  have q : MeasurePreserving (fun p : (Fin M → Y) × (S.Marks → ℝ) => fun q => p.2 (S.slot q)) (Stir.site M S.Marks S.ν) (gauss (Fin N × r)) := hπ.comp measurePreserving_snd
  have j := integral_map (μ := Stir.site M S.Marks S.ν) q.measurable.aemeasurable mv.aestronglyMeasurable
  rw [q.map_eq] at j
  rw [v, j]

/-- **The pressure at the end with separate rows.** -/
theorem level_end (hθ : S.θ = 0) (hx : S.x = 0) (E : Finset (Fin M)) (hN : 0 < N) (inv : Rotation.Invariant (S.ρ.map fr)) {a : ℝ → Mat r} {L : Mat r} (h : Fits s a) (h0 : 0 ≤ a 0) (mono : MonotoneOn a (Ico 0 1)) (hL : L.PosDef)
    (hA : ∀ d ≤ k, trail S.P.A d = a (code s d)) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (hE : (gap (Bp a L (code s k)) δ + L).PosDef) (hp : 0 < (gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) :
    S.level E ≤ S.c.lift + E.card * cellOf S.ν s S.h (fun α l β => S.P.B l α β) + N * cap a L (Bp a L (code s k)) (gap (Bp a L (code s k)) δ) δ -
      Real.log ((gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) := by
  rw [S.level_rows hθ, S.level_empty hθ hx]
  have q := h.beam_le h0 mono hL hN inv hA δ0 δ1 hE hp
  linarith
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.level_end
