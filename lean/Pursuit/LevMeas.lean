import Pursuit.GainLow
/-! **The log normalizers as functions of the amplitudes.** They are measurable, and close to the log
normalizer of the original rows. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Clock Projection.Clock.Bulk

namespace Stir
variable {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ} {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] {J : Type} [Fintype J] [DecidableEq J]
  (S : Stir ι k Y M U J) (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]

/-- **The mean log normalizer is measurable in the amplitudes.** -/
theorem level_meas : Measurable fun x : J → ℝ => S.level c ρ ν x := by
  have hm : Measurable fun q : ((J → ℝ) × (((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ))) × U => S.H q.1.1 q.1.2 q.2 := by
    have mk : Measurable fun q : ((J → ℝ) × (((Fin M → Y) × (ι → ℝ)) × (Fin k → ι → ℝ))) × U => (Fin.cons q.1.2.1.2 q.1.2.2 : Coef ι k) :=
      cons_meas.comp (measurable_fst.snd.fst.snd.prodMk measurable_fst.snd.snd)
    simp only [H]
    refine Measurable.add (S.B_meas.comp ((measurable_fst.snd.fst.fst.prodMk mk).prodMk measurable_snd)) ?_
    exact Finset.measurable_fun_sum _ fun i _ => ((measurable_pi_apply i).comp measurable_fst.fst).mul ((S.pair_meas i).comp (mk.prodMk measurable_snd))
  have em : Measurable fun q : ((J → ℝ) × (((Fin M → Y) × (ι → ℝ)) × c.A)) × (c.J × U) => c.energy (S.H q.1.1) q.1.2 q.2 := by
    have m : Measurable fun q : c.J × (((J → ℝ) × (((Fin M → Y) × (ι → ℝ)) × c.A)) × U) =>
        Real.log (c.w q.1 (c.forget q.2.1.2.2)) + S.H q.2.1.1 (q.2.1.2.1, c.br q.1 q.2.1.2.2) q.2.2 :=
      measurable_from_prod_countable_right fun i => ((c.wm i).comp (c.proj.measurable.comp measurable_fst.snd.snd)).log.add
        (hm.comp ((measurable_fst.fst.prodMk (measurable_fst.snd.fst.prodMk ((c.brm i).comp measurable_fst.snd.snd))).prodMk measurable_snd))
    exact m.comp (measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd))
  have pm : Measurable fun q : (J → ℝ) × (((Fin M → Y) × (ι → ℝ)) × c.A) => c.press ρ (S.H q.1) q.2 :=
    (em.exp.stronglyMeasurable.integral_prod_right (ν := c.base ρ)).measurable.log
  exact (pm.stronglyMeasurable.integral_prod_right (ν := (site M ι ν).prod c.μ)).measurable
end Stir

namespace Floor
variable {r : Type} [Fintype r] [DecidableEq r] {Y : Type} [MeasurableSpace Y] (F : Floor r Y)

theorem lev_meas (n N m : ℕ) : Measurable fun x : ℕ → ℝ => F.lev n N x m := by
  by_cases hm : m ≤ F.sizes.M N
  · have a := (((F.scene n N 0).sys (front hm)).level_meas (F.scene n N 0).c (F.scene n N 0).ρ (F.scene n N 0).ν).comp (measurable_pi_lambda (fun (x : ℕ → ℝ) (j : Fin (N + 1)) => x j) fun j => measurable_pi_apply _)
    have b := a.sub_const (F.scene n N 0).c.lift
    have e : (fun x : ℕ → ℝ => F.lev n N x m) = fun x => ((F.scene n N 0).sys (front hm)).level (F.scene n N 0).c (F.scene n N 0).ρ (F.scene n N 0).ν (fun j : Fin (N + 1) => x j) - (F.scene n N 0).c.lift := funext fun x => F.lev_eq n N x hm
    rw [e]
    exact b
  · have : (fun x : ℕ → ℝ => F.lev n N x m) = fun _ => 0 := funext fun x => dif_neg hm
    rw [this]; exact measurable_const

theorem tilt_meas (n N : ℕ) (y : ℝ) : Measurable fun x : ℕ → ℝ => tilt (F.lev n N x) y :=
  ((F.lev_meas n N _).const_mul _).add ((F.lev_meas n N _).const_mul _)

theorem gain_meas (n N : ℕ) : Measurable fun x : ℕ → ℝ => F.gain n N x := (F.tilt_meas n (N + 1) _).sub (F.tilt_meas n N _)

variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- **The distance from the original rows.** -/
theorem lev_near (n N : ℕ) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2) :
    |tilt (F.lev n N x) (F.α * (F.D₀ + N : ℕ)) - quench F.h F.ν (F.σ N) (F.E N)| ≤ 16 * F.sizes.g N + (F.h.b + 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (Fintype.card r * (Fintype.card r * 2)))))) := by
  set e₀ : ℝ := 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (Fintype.card r * (Fintype.card r * 2))))) with he
  have a : |F.lev n N x (F.rows N) - quench F.h F.ν (F.σ N) (F.E N)| ≤ 16 * F.sizes.g N := by
    have a1 := (F.plan.series n).level_near N (w := (Real.pi / 2, x)) hx
    have a2 : (F.plan.series n).ground N (Real.pi / 2) = quench F.h F.ν (F.σ N) (F.E N) + (F.scene n N x).c.lift := F.plan.ground_rows n N
    have a3 : (F.plan.series n).level N (Real.pi / 2, x) = (F.scene n N x).level (front (F.rows_le N)) := rfl
    rw [a2, a3] at a1
    rw [F.lev_eq n N x (F.rows_le N)]
    refine (le_of_eq ?_).trans a1
    congr 1; ring
  have full := (F.P n).full
  have b : |F.lev n N x (F.rows N + 1) - F.lev n N x (F.rows N)| ≤ F.h.b + e₀ := by
    have b1 := F.rows_near n N x full le_rfl (F.rows_next N).1
    have b2 := F.dev_bound n N x full (F.E N)
    have b3 : 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (F.scene n N x).dev (F.E N) (F.P n).B))) ≤ e₀ := by rw [he]; gcongr
    have b4 := cell_abs (F.h0 n) F.ν F.h fun α l β => (F.P n).B l α β
    have b5 := abs_add_le (F.lev n N x (F.rows N + 1) - F.lev n N x (F.rows N) - cellOf F.ν (F.s n) F.h fun α l β => (F.P n).B l α β) (cellOf F.ν (F.s n) F.h fun α l β => (F.P n).B l α β)
    rw [sub_add_cancel] at b5
    linarith
  obtain ⟨f0, f1⟩ : 0 ≤ F.α * ((F.D₀ + N : ℕ) : ℝ) - F.rows N ∧ F.α * ((F.D₀ + N : ℕ) : ℝ) - F.rows N ≤ 1 := frac_in (mul_nonneg F.α0 (Nat.cast_nonneg (F.D₀ + N)))
  have e : tilt (F.lev n N x) (F.α * (F.D₀ + N : ℕ)) = F.lev n N x (F.rows N) + (F.α * (F.D₀ + N : ℕ) - F.rows N) * (F.lev n N x (F.rows N + 1) - F.lev n N x (F.rows N)) := by
    rw [tilt]; change (1 - (F.α * (F.D₀ + N : ℕ) - F.rows N)) * F.lev n N x (F.rows N) + (F.α * (F.D₀ + N : ℕ) - F.rows N) * F.lev n N x (F.rows N + 1) = _
    ring
  have c : |(F.α * (F.D₀ + N : ℕ) - F.rows N) * (F.lev n N x (F.rows N + 1) - F.lev n N x (F.rows N))| ≤ F.h.b + e₀ := by
    rw [abs_mul, abs_of_nonneg f0]
    exact (mul_le_of_le_one_left (abs_nonneg _) f1).trans b
  have d := abs_add_le (F.lev n N x (F.rows N) - quench F.h F.ν (F.σ N) (F.E N)) ((F.α * (F.D₀ + N : ℕ) - F.rows N) * (F.lev n N x (F.rows N + 1) - F.lev n N x (F.rows N)))
  rw [e]
  refine (le_of_eq ?_).trans (d.trans (add_le_add a c))
  congr 1; ring

/-- The mean over the amplitudes. -/
def score (n N : ℕ) : ℝ := ∫ x, tilt (F.lev n N x) (F.α * (F.D₀ + N : ℕ)) ∂amps

theorem score_int (n N : ℕ) : Integrable (fun x => tilt (F.lev n N x) (F.α * (F.D₀ + N : ℕ))) amps := by
  refine Integrable.of_bound (F.tilt_meas n N _).aestronglyMeasurable (16 * F.sizes.g N + (F.h.b + 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (Fintype.card r * (Fintype.card r * 2)))))) + |quench F.h F.ν (F.σ N) (F.E N)|) ?_
  filter_upwards [amps_range] with x hx
  have a := F.lev_near n N hx
  have b := abs_add_le (tilt (F.lev n N x) (F.α * (F.D₀ + N : ℕ)) - quench F.h F.ν (F.σ N) (F.E N)) (quench F.h F.ν (F.σ N) (F.E N))
  rw [sub_add_cancel] at b
  rw [Real.norm_eq_abs]; linarith

theorem score_near (n N : ℕ) : score F n N ≤ quench F.h F.ν (F.σ N) (F.E N) + (16 * F.sizes.g N + (F.h.b + 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (Fintype.card r * (Fintype.card r * 2))))))) := by
  have a := integral_mono_ae (F.score_int n N) (integrable_const (quench F.h F.ν (F.σ N) (F.E N) + (16 * F.sizes.g N + (F.h.b + 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (Fintype.card r * (Fintype.card r * 2))))))))) (by
    filter_upwards [amps_range] with x hx
    have := (abs_le.mp (F.lev_near n N hx)).2
    linarith)
  rwa [integral_const, probReal_univ, one_smul] at a

theorem score_gain (n N : ℕ) : Integrable (F.gain n N) amps ∧ ∫ x, F.gain n N x ∂amps = score F n (N + 1) - score F n N :=
  ⟨(F.score_int n (N + 1)).sub (F.score_int n N), integral_sub (F.score_int n (N + 1)) (F.score_int n N)⟩
end Floor
end Projection.Gibbs
#print axioms Projection.Gibbs.Stir.level_meas
#print axioms Projection.Gibbs.Floor.score_near
#print axioms Projection.Gibbs.Floor.score_gain
