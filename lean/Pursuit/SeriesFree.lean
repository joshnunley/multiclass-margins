import Pursuit.SeriesTree
/-! **The perturbations change the mean log normalizer by at most their total size.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered

section probe
variable {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S] [Nonempty S] {φ : Field Ω T} {G : Measure S} [SigmaFinite G] [NeZero G] (p : Probe φ G)

/-- The mean of the linear term is at most twice the variance times the strength. -/
theorem Probe.slope_le (x : ℝ) : |∫ ω, mean G (p.H ω) (p.g ω) x ∂φ.P| ≤ |x| * (2 * p.v) := by
  rw [(p.total x).2, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  have q : |(p.energy x).av 1 fun ω s => p.next x ω (s 0)| ≤ p.v := by
    have n1 (ω : Ω) : |∫ s, p.next x ω (s 0) ∂(Measure.pi fun _ : Fin 1 => (p.energy x).gibbs ω)| ≤ p.v := by
      have : IsZeroOrProbabilityMeasure ((p.energy x).gibbs ω) := by unfold Energy.gibbs; infer_instance
      have z : (Measure.pi fun _ : Fin 1 => (p.energy x).gibbs ω).real univ ≤ 1 := by
        rw [measureReal_def, Measure.pi_univ]
        simp only [Finset.univ_unique, Finset.prod_singleton]
        exact measureReal_le_one
      have h : ‖∫ s, p.next x ω (s 0) ∂(Measure.pi fun _ : Fin 1 => (p.energy x).gibbs ω)‖ ≤ p.v * _ :=
        norm_integral_le_of_norm_le_const (Eventually.of_forall fun s => p.next_le x ω (s 0))
      exact h.trans (mul_le_of_le_one_right p.v_nonneg z)
    have h : ‖(p.energy x).av 1 fun ω s => p.next x ω (s 0)‖ ≤ p.v * φ.P.real univ := norm_integral_le_of_norm_le_const (Eventually.of_forall n1)
    simpa using h
  have := (abs_sub p.v ((p.energy x).av 1 fun ω s => p.next x ω (s 0))).trans (add_le_add (abs_of_nonneg p.v_nonneg).le q)
  linarith

/-- The change of the mean log normalizer. -/
theorem Probe.lift_le (hi : ∀ x, Integrable (fun ω => free G (p.H ω) (p.g ω) x) φ.P) (y : ℝ) :
    0 ≤ ∫ ω, free G (p.H ω) (p.g ω) y ∂φ.P - ∫ ω, free G (p.H ω) (p.g ω) 0 ∂φ.P ∧
      ∫ ω, free G (p.H ω) (p.g ω) y ∂φ.P - ∫ ω, free G (p.H ω) (p.g ω) 0 ∂φ.P ≤ 2 * y ^ 2 * p.v := by
  have sec (a b : ℝ) : (b - a) * ∫ ω, mean G (p.H ω) (p.g ω) a ∂φ.P ≤ ∫ ω, free G (p.H ω) (p.g ω) b ∂φ.P - ∫ ω, free G (p.H ω) (p.g ω) a ∂φ.P := by
    rw [← integral_const_mul, ← integral_sub (hi b) (hi a)]
    exact integral_mono_ae ((p.total a).1.const_mul _) ((hi b).sub (hi a)) (p.dom.mono fun ω h => h.secant a b)
  have z : ∫ ω, mean G (p.H ω) (p.g ω) 0 ∂φ.P = 0 := by rw [(p.total 0).2, zero_mul]
  have a := sec 0 y
  have b := sec y 0
  rw [z, mul_zero] at a
  refine ⟨a, ?_⟩
  have c := p.slope_le y
  have d : y * ∫ ω, mean G (p.H ω) (p.g ω) y ∂φ.P ≤ |y| * (|y| * (2 * p.v)) :=
    (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left c (abs_nonneg _))
  have e := abs_mul_abs_self y
  have f : |y| * (|y| * (2 * p.v)) = 2 * y ^ 2 * p.v := by rw [← mul_assoc, e]; ring
  linarith
end probe

namespace Stir
variable {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ} {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] {J : Type} [Fintype J] [DecidableEq J]
  (S : Stir ι k Y M U J) (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]

/-- The mean log normalizer. -/
def level (x : J → ℝ) : ℝ := ∫ ω, c.press ρ (S.H x) ω ∂(site M ι ν).prod c.μ

theorem level_step (h0 : ∀ i, 0 < s i) (x : J → ℝ) (j : J) (y : ℝ) :
    0 ≤ S.level c ρ ν (Function.update x j y) - S.level c ρ ν (Function.update x j 0) ∧
      S.level c ρ ν (Function.update x j y) - S.level c ρ ν (Function.update x j 0) ≤ 2 * y ^ 2 * S.V j := by
  obtain ⟨ψ, h⟩ := c.exists_whole (Measure.pi fun _ : Fin M => ν)
  have : Nonempty (c.J × U) := by
    have := ρ.nonempty_of_neZero
    infer_instance
  have nz := base_ne c ρ
  have law : (ψ.pull (S.aim_meas c j)).P = (site M ι ν).prod c.μ := h.law
  have fr (y : ℝ) (ω) : free (c.base ρ) ((S.probe c ρ ν x j h).H ω) ((S.probe c ρ ν x j h).g ω) y = c.press ρ (S.H (Function.update x j y)) ω := by
    unfold free Bush.press
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact congrArg Real.exp (S.split_energy c ν x j y h ω z).symm
  have q := (S.probe c ρ ν x j h).lift_le (fun y => by
    simp_rw [fr]
    rw [law]
    exact (c.press_mean (ρ := ρ) (mass1_light (ι := ι) (S.K0 _)) h0 (S.load _) (S.a_int ν _)).1) y
  simp_rw [fr] at q
  rw [law] at q
  exact q

/-- **The total change.** -/
theorem level_near (h0 : ∀ i, 0 < s i) (x : J → ℝ) :
    0 ≤ S.level c ρ ν x - S.level c ρ ν 0 ∧ S.level c ρ ν x - S.level c ρ ν 0 ≤ 2 * ∑ j, x j ^ 2 * S.V j := by
  have key (A : Finset J) : 0 ≤ S.level c ρ ν (fun j => if j ∈ A then x j else 0) - S.level c ρ ν 0 ∧
      S.level c ρ ν (fun j => if j ∈ A then x j else 0) - S.level c ρ ν 0 ≤ 2 * ∑ j ∈ A, x j ^ 2 * S.V j := by
    induction A using Finset.induction_on with
    | empty => simp [show (fun _ : J => (0:ℝ)) = 0 from rfl]
    | insert a A ha ih =>
      have e1 : (fun j => if j ∈ insert a A then x j else 0) = Function.update (fun j => if j ∈ A then x j else 0) a (x a) := by
        funext j
        by_cases hj : j = a
        · subst hj; simp
        · simp [Finset.mem_insert, hj]
      have e2 : (fun j => if j ∈ A then x j else 0) = Function.update (fun j => if j ∈ A then x j else 0) a 0 := by
        funext j
        by_cases hj : j = a
        · subst hj; simp [ha]
        · simp [Function.update_of_ne hj]
      have t := S.level_step c ρ ν h0 (fun j => if j ∈ A then x j else 0) a (x a)
      rw [← e1, ← e2] at t
      rw [Finset.sum_insert ha]
      constructor <;> linarith [t.1, t.2, ih.1, ih.2]
  simpa using key Finset.univ
end Stir

namespace Series
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {Θ : Type} [MeasurableSpace Θ] (S : Series r s Θ)

/-- The mean log normalizer of a system at given amplitudes. -/
def level (N : ℕ) (w : Θ × (ℕ → ℝ)) : ℝ := (S.sys N w.1).level (S.tr N) (S.ρ N) (S.ν N) fun j => w.2 j

/-- The mean log normalizer without perturbation. -/
def ground (N : ℕ) (θ : Θ) : ℝ := (S.sys N θ).level (S.tr N) (S.ρ N) (S.ν N) 0

theorem level_near (N : ℕ) {w : Θ × (ℕ → ℝ)} (hw : ∀ i, w.2 i ∈ Ioc (1:ℝ) 2) : |S.level N w - S.ground N w.1| ≤ 16 * S.g N := by
  have a := (S.sys N w.1).level_near (S.tr N) (S.ρ N) (S.ν N) S.h0 fun j => w.2 j
  have b : ∑ j : Fin (N + 1), w.2 j ^ 2 * S.V N j ≤ ∑ j, 4 * S.V N j := Finset.sum_le_sum fun j _ => by
    have := hw j
    exact mul_le_mul_of_nonneg_right (by nlinarith [this.1, this.2]) (S.V_pos N j).le
  rw [← Finset.mul_sum] at b
  have c := S.V_sum N
  have d : (S.sys N w.1).V = S.V N := rfl
  rw [d] at a
  refine abs_le.mpr ⟨?_, a.2.trans ?_⟩
  · have g0 := S.g_pos N
    have a1 := a.1
    change 0 ≤ S.level N w - S.ground N w.1 at a1
    linarith
  · linarith
end Series
end Projection.Gibbs
#print axioms Projection.Gibbs.Series.level_near
