import Pursuit.Stir
/-! **The identity for one perturbation of a finite system.** -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

/-- Integrability at all integer strengths gives it at all strengths. -/
theorem Dom.of_int {S : Type} [MeasurableSpace S] {G : Measure S} {H g : S → ℝ} (hH : Measurable H) (hg : Measurable g)
    (h : ∀ n : ℤ, Integrable (fun σ => Real.exp (H σ + n * g σ)) G) : Dom G H g := fun x => by
  obtain ⟨n, hn⟩ := exists_nat_ge |x|
  refine ((h n).add (h (-n))).mono' (hH.add (hg.const_mul x)).exp.aestronglyMeasurable (Eventually.of_forall fun σ => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Pi.add_apply]
  have a : x * g σ ≤ n * |g σ| := (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hn (abs_nonneg _))
  push_cast
  rcases abs_cases (g σ) with ⟨q, -⟩ | ⟨q, -⟩ <;> rw [q] at a
  · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
  · exact (Real.exp_le_exp.mpr (by linarith)).trans (le_add_of_nonneg_left (Real.exp_pos _).le)

/-- A probe with a concentration bound is calm. -/
theorem Probe.calmed {Ω T S : Type} [MeasurableSpace Ω] [MeasurableSpace T] [MeasurableSpace S] [Nonempty S] {φ : Field Ω T} {G : Measure S}
    [SigmaFinite G] [NeZero G] (p : Probe φ G) {δ : ℝ} (hi : ∀ x ∈ room, Integrable (fun ω => free G (p.H ω) (p.g ω) x) φ.P)
    (hc : ∀ x ∈ room, ∫ ω, |free G (p.H ω) (p.g ω) x - ∫ ω', free G (p.H ω') (p.g ω') x ∂φ.P| ∂φ.P ≤ δ) : Calm φ.P G p.H p.g p.v δ where
  meas := p.meas
  meas' := p.g_meas
  dom := p.dom
  int := hi
  int' x _ := (p.total x).1
  conc := hc
  size x hx := by
    have x0 : 0 ≤ x := by have := hx.1; norm_num at this; linarith
    rw [(p.total x).2, abs_mul, abs_of_nonneg x0]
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
    nlinarith

variable {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ} {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] {J : Type} [Fintype J] [DecidableEq J]

namespace Stir
variable (S : Stir ι k Y M U J) (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]

omit [Fintype J] [DecidableEq J] in
theorem top (i : c.J) : c.dist i i = k := sched_diag c.shape i

omit [Fintype J] [DecidableEq J] in
theorem top_le (i j : c.J) : c.dist i j ≤ k := Color.Schedule.height c.shape i j

/-- The direction of a perturbation at a leaf and a state. -/
def aim (j : J) (z : c.J × U) : c.J × Coef ι k := (z.1, S.t j z.2)

omit [Fintype J] [DecidableEq J] in
theorem aim_meas (j : J) : Measurable (S.aim c j) := measurable_fst.prodMk ((S.t_meas j).comp measurable_snd)

omit [IsProbabilityMeasure ν] in
/-- The energy without one perturbation, and with it at strength `y`. -/
theorem split_energy (x : J → ℝ) (j : J) (y : ℝ) {ψ : Field (((Fin M → Y) × (ι → ℝ)) × c.A) (c.J × Coef ι k)}
    (h : Whole (Measure.pi fun _ : Fin M => ν) c ψ) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) (z : c.J × U) :
    c.energy (S.H (Function.update x j y)) ω z = c.energy (S.H (Function.update x j 0)) ω z + y * ψ.g ω (S.aim c j z) := by
  simp only [Bush.energy]
  rw [S.H_update, ← add_assoc, aim, h.g]
  rfl

/-- **One perturbation as a probe.** -/
def probe (x : J → ℝ) (j : J) {ψ : Field (((Fin M → Y) × (ι → ℝ)) × c.A) (c.J × Coef ι k)}
    (h : Whole (Measure.pi fun _ : Fin M => ν) c ψ) : Probe (ψ.pull (S.aim_meas c j)) (c.base ρ) where
  H := c.energy (S.H (Function.update x j 0))
  meas := c.energy_meas (S.load _)
  τ := id
  τ_meas := measurable_id
  cov z z' := meet (c.dist z.1 z'.1) (S.t j z.2) (S.t j z'.2)
  cov_meas := (meet_meas c).comp (((S.aim_meas c j).comp measurable_fst).prodMk ((S.aim_meas c j).comp measurable_snd))
  v := S.V j
  diag z := by simp only [id, top, S.size]
  cov_le z z' := meet_sq_le _ _ _ (S.size _ _) (S.size _ _)
  size_le z := by
    change ψ.size (z.1, S.t j z.2) ≤ _
    rw [h.size, ← S.size j z.2, meet_top]
    exact le_of_eq (Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => sq _)
  add ε z ω z' := h.add ε _ _ _ _ _
  calm ε z ω z' := by
    change c.energy _ (ψ.move ε (z.1, S.t j z.2) ω) z' = _
    set ω' := ψ.move ε (z.1, S.t j z.2) ω with hω
    have m : (Fin.cons ω'.1.2 (c.br z'.1 ω'.2) : Coef ι k) = fun l i => (Fin.cons ω.1.2 (c.br z'.1 ω.2) : Coef ι k) l i + if (l:ℕ) ≤ c.dist z.1 z'.1 then ε * S.t j z.2 l i else 0 := by
      funext l i
      exact h.move ε z.1 (S.t j z.2) ω z'.1 l i
    have o (i : J) (hi : i ≠ j) : pair (S.t i z'.2) (Fin.cons ω'.1.2 (c.br z'.1 ω'.2)) = pair (S.t i z'.2) (Fin.cons ω.1.2 (c.br z'.1 ω.2)) := by
      have a := h.add ε z.1 (S.t j z.2) ω z'.1 (S.t i z'.2)
      rw [S.orth j i hi.symm, mul_zero, add_zero, h.g, h.g] at a
      exact a
    simp only [Bush.energy]
    rw [h.fix]
    congr 1
    simp only [H]
    rw [m, S.calm, ← m, h.fst]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : i = j
    · subst hi; simp
    · rw [o i hi]
  dom := by
    have e (n : ℤ) := c.sway (ρ := ρ) (mass1_light (ι := ι) (S.K0 (Function.update x j n))) (S.load (Function.update x j n)) (site M ι ν)
    have law : (ψ.pull (S.aim_meas c j)).P = (site M ι ν).prod c.μ := h.law
    rw [law]
    filter_upwards [ae_all_iff.mpr fun n => (e n).choose_spec.2] with ω hω
    refine Dom.of_int ((c.energy_meas (S.load _)).comp measurable_prodMk_left) ((ψ.pull (S.aim_meas c j)).meas.comp measurable_prodMk_left) fun n => ?_
    refine (hω n).int.congr (Eventually.of_forall fun z => ?_)
    exact congrArg Real.exp (S.split_energy c ν x j n h ω z)

/-- **The linear term of one perturbation is close to its mean.** -/
theorem drift_small (h0 : ∀ i, 0 < s i) (hM : 0 < M) (x : J → ℝ) (j : J) (hV : 0 < S.V j) {ψ : Field (((Fin M → Y) × (ι → ℝ)) × c.A) (c.J × Coef ι k)}
    (h : Whole (Measure.pi fun _ : Fin M => ν) c ψ) {L₁ : ℝ} (h1 : ∀ y ∈ room, ∀ u, len (∑ i, Function.update x j y i • S.t i u 0) ≤ L₁) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1 / 2) :
    ∫⁻ y in Ioc (1:ℝ) 2, drift (ψ.pull (S.aim_meas c j)).P (c.base ρ) (S.probe c ρ ν x j h).H (S.probe c ρ ν x j h).g y ≤
      ENNReal.ofReal (4 * √(S.V j) + 3 * (2 * c.noise + 3 * (S.r * √M) + 6 * (S.L + L₁)) / a + 10 * S.V j * a) := by
  have : Nonempty (c.J × U) := by
    have := ρ.nonempty_of_neZero
    infer_instance
  have nz : NeZero (c.base ρ) := by
    obtain ⟨i⟩ : Nonempty c.J := inferInstance
    refine ⟨fun e => ?_⟩
    have q : (c.base ρ) ({i} ×ˢ univ) = 1 := by rw [Bush.base, Measure.prod_prod, Measure.count_singleton, measure_univ, one_mul]
    rw [e] at q
    simp at q
  have law : (ψ.pull (S.aim_meas c j)).P = (site M ι ν).prod c.μ := h.law
  have fr (ω) (y : ℝ) : free (c.base ρ) ((S.probe c ρ ν x j h).H ω) ((S.probe c ρ ν x j h).g ω) y = c.press ρ (S.H (Function.update x j y)) ω := by
    unfold free Bush.press
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    exact congrArg Real.exp (S.split_energy c ν x j y h ω z).symm
  refine ((S.probe c ρ ν x j h).calmed (δ := 2 * c.noise + 3 * (S.r * √M) + 6 * (S.L + L₁)) (fun y _ => ?_) fun y hy => ?_).drift_le ha ha' hV
  · simp_rw [fr]
    rw [law]
    exact (c.press_mean (ρ := ρ) (mass1_light (ι := ι) (S.K0 _)) h0 (S.load _) (S.a_int ν _)).1
  · simp_rw [fr]
    rw [law]
    exact S.steady c ρ ν h0 hM _ (h1 y hy)
end Stir
end Projection.Gibbs
#print axioms Projection.Gibbs.Stir.probe
#print axioms Projection.Gibbs.Stir.drift_small
