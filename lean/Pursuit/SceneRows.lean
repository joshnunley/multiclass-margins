import Pursuit.SceneEnd
/-! **The end of the interpolation with the original rows.** The energy does not see the tree there, so
the tree only adds the mean log mass. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

/-- The recursion does not change a function of the root alone. -/
theorem value_const {X : Type} [MeasurableSpace X] {κ : Measure X} [IsProbabilityMeasure κ] : ∀ (k : ℕ) (s : Fin k → ℝ) (_ : ∀ i, 0 < s i) {P : Type} {f : P × (Fin k → X) → ℝ} {F : P → ℝ} (_ : ∀ p x, f (p, x) = F p) (p : P),
    value κ k s f p = F p := by
  intro k
  induction k with
  | zero => intro s _ P f F h p; exact h p _
  | succ k ih =>
    intro s hs P f F h p
    have a (x : X) : value κ k (Fin.tail s) (shift f) (p, x) = F p := ih (Fin.tail s) (fun i => hs _) (F := fun q : P × X => F q.1) (fun q y => h _ _) (p, x)
    simp only [value, a]
    change Real.log (∫ _, Real.exp (s 0 * F p) ∂κ) / s 0 = _
    rw [integral_const, probReal_univ, one_smul, Real.log_exp, mul_div_cancel_left₀ _ (hs 0).ne']

section plain
variable {r : Type} [Fintype r] {M N : ℕ} {Y : Type} [MeasurableSpace Y]

/-- **The energy of the rows** in a state. -/
def rowpot [DecidableEq r] (h : Pot Y r) (E : Finset (Fin M)) (y : Fin M → Y) (g : Fin M × Fin N → ℝ) (u : St N r) : ℝ := ∑ i ∈ E, h.f (y i) fun α => ∑ a, fr u a α * g (i, a)

/-- **The mean log normalizer** of the original rows. -/
def quench [DecidableEq r] (h : Pot Y r) (ν : Measure Y) (ρ : Measure (St N r)) (E : Finset (Fin M)) : ℝ :=
  ∫ z, Real.log (∫ u, Real.exp (rowpot h E z.1 z.2 u) ∂ρ) ∂(Measure.pi fun _ : Fin M => ν).prod (gauss (Fin M × Fin N))
end plain

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

/-- The place of a mark of a row. -/
def spot (q : Fin M × Fin N) : S.Marks := .inl (.inl q)

theorem spot_inj : Function.Injective S.spot := fun p q h => by simpa [spot] using h

/-- **The pressure at the end with the original rows.** -/
theorem level_rows_end (hθ : S.θ = Real.pi / 2) (hx : S.x = 0) (E : Finset (Fin M)) : S.level E = quench S.h S.ν S.ρ E + S.c.lift := by
  have m := (S.c.press_mean (ρ := S.ρ) (σ := Stir.site M S.Marks S.ν) (mass1_light (ι := S.Marks) ((S.sys E).K0 S.x)) S.h0 ((S.sys E).load S.x) ((S.sys E).a_int S.ν _)).2
  change ∫ ω, S.c.press S.ρ ((S.sys E).H S.x) ω ∂(Stir.site M S.Marks S.ν).prod S.c.μ = _
  rw [m]
  congr 1
  have en (z : ((Fin M → Y) × (S.Marks → ℝ)) × (Fin k → S.Marks → ℝ)) (u : St N r) : (S.sys E).H S.x z u = rowpot S.h E z.1.1 (fun q => z.1.2 (S.spot q)) u := by
    change S.P.net X S.θ S.h E z.1.1 (fun i w => (Fin.cons z.1.2 z.2 : Coef S.Marks k) i (.inl w)) (fr u) + ∑ j, S.x j * _ = _
    simp only [hx, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, Rig.net, Rig.row_pair, Rig.fld_pair, hθ, Real.cos_pi_div_two, Real.sin_pi_div_two, one_mul]
    rfl
  have v (p : (Fin M → Y) × (S.Marks → ℝ)) : root (gauss S.Marks) s S.ρ ((S.sys E).H S.x) p = Real.log (∫ u, Real.exp (rowpot S.h E p.1 (fun q => p.2 (S.spot q)) u) ∂S.ρ) :=
    value_const k s S.h0 (F := fun p : (Fin M → Y) × (S.Marks → ℝ) => Real.log (∫ u, Real.exp (rowpot S.h E p.1 (fun q => p.2 (S.spot q)) u) ∂S.ρ)) (fun p x => by unfold pool; simp only [en]) p
  have hπ : MeasurePreserving (fun x : S.Marks → ℝ => fun q => x (S.spot q)) (gauss S.Marks) (gauss (Fin M × Fin N)) := draw_sub (μ := gaussianReal 0 1) S.spot_inj
  have q := (MeasurePreserving.id (Measure.pi fun _ : Fin M => S.ν)).prod hπ
  have mF : AEStronglyMeasurable (fun z : (Fin M → Y) × (Fin M × Fin N → ℝ) => Real.log (∫ u, Real.exp (rowpot S.h E z.1 z.2 u) ∂S.ρ)) ((Measure.pi fun _ : Fin M => S.ν).prod (gauss (Fin M × Fin N))) := by
    have mr : Measurable (Function.uncurry fun (z : (Fin M → Y) × (Fin M × Fin N → ℝ)) (u : St N r) => Real.exp (rowpot S.h E z.1 z.2 u)) := by
      have one (i : Fin M) : Measurable fun q : ((Fin M → Y) × (Fin M × Fin N → ℝ)) × St N r => S.h.f (q.1.1 i) fun α => ∑ a, fr q.2 a α * q.1.2 (i, a) := by
        have ma : Measurable fun q : ((Fin M → Y) × (Fin M × Fin N → ℝ)) × St N r => (q.1.1 i, fun α => ∑ a, fr q.2 a α * q.1.2 (i, a)) :=
          ((measurable_pi_apply i).comp measurable_fst.fst).prodMk (measurable_pi_lambda _ fun α => Finset.measurable_fun_sum _ fun a _ =>
            ((fr_meas a α).comp measurable_snd).mul ((measurable_pi_apply (i, a)).comp measurable_fst.snd))
        have := S.h.f_meas.comp ma
        simp only [Function.comp_def] at this
        exact this
      exact Real.measurable_exp.comp (Finset.measurable_fun_sum _ fun i _ => one i)
    exact (mr.stronglyMeasurable.integral_prod_right (ν := S.ρ)).measurable.log.aestronglyMeasurable
  have j := integral_map (μ := (Measure.pi fun _ : Fin M => S.ν).prod (gauss S.Marks)) q.measurable.aemeasurable (by rw [q.map_eq]; exact mF)
  rw [q.map_eq] at j
  rw [quench, j]
  exact integral_congr_ae (Eventually.of_forall v)
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.level_rows_end
