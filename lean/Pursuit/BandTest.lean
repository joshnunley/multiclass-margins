import Pursuit.Band
import Pursuit.SceneNear
import Pursuit.LanesMono
import Pursuit.TreeSwap
/-! **Products of first derivatives of one row.** Averages in a system of rows are integrals, and the
product of the first derivatives of one row at two states can be replaced by its mean at the common
depth. The law of the common depth, and of the depth with one state, is that of the tree. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk Projection.Observation

namespace Band
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M : ℕ} {a Z : Type} [Fintype a] [Fintype Z] {Y U : Type} [MeasurableSpace Y] [MeasurableSpace U]
  (S : Band r s M a Z Y U)

theorem light : Light (gauss (Bench M a r Z)) fun x => S.K * mass1 x := mass1_light S.K0

theorem joint (E : Finset (Fin M)) (n : ℕ) : ∃ Q : Measure ((((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U)), IsProbabilityMeasure Q ∧
    ∀ Φ : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) → (Fin n → S.c.J × U) → ℝ, Measurable (Function.uncurry Φ) → (∃ K, ∀ ω z, |Φ ω z| ≤ K) → S.av E n Φ = ∫ p, Φ p.1 p.2 ∂Q :=
  S.c.exists_joint (σ := (Measure.pi fun _ : Fin M => S.ν).prod (gauss (Bench M a r Z))) (ρ := S.ρ) S.light (S.load E) n

theorem input_at (i : Fin M) : Measurable fun q : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (S.c.J × U) => S.input i q.1 q.2 := measurable_pi_lambda _ fun α => by
  have a : Measurable fun q : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (S.c.J × U) => (marks S.c q.1 q.2.1, q.2.2) := ((Plain.marks_at S.c).comp (measurable_fst.prodMk measurable_snd.fst)).prodMk measurable_snd.snd
  have b := (pair_form (S.ray_meas i α)).comp a
  exact b

theorem slope_at (i : Fin M) (α : r) {n : ℕ} (b : Fin n) : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => S.h.f1 α (p.1.1.1 i) (S.input i p.1 (p.2 b)) := by
  have u : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => (p.1, p.2 b) := measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd)
  have a' : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => S.input i p.1 (p.2 b) := by
    have h := (S.input_at i).comp u
    simp only [Function.comp_def] at h
    exact h
  have y : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => p.1.1.1 i := (measurable_pi_apply i).comp measurable_fst.fst.fst
  have w : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => (p.1.1.1 i, S.input i p.1 (p.2 b)) := y.prodMk a'
  have h := (S.h.f1_meas α).comp w
  simp only [Function.comp_def, Function.uncurry] at h
  exact h

theorem depth_at {T : Type} [MeasurableSpace T] (g : ℕ → T) {n : ℕ} (b c : Fin n) : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => g (S.c.dist (p.2 b).1 (p.2 c).1) := by
  have a (b : Fin n) : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => (p.2 b).1 := ((measurable_pi_apply b).comp measurable_snd).fst
  exact (measurable_of_countable fun q : S.c.J × S.c.J => g (S.c.dist q.1 q.2)).comp ((a b).prodMk (a c))

theorem state_at {n : ℕ} (b : Fin n) : Measurable fun p : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) × (Fin n → S.c.J × U) => (p.2 b).2 := ((measurable_pi_apply b).comp measurable_snd).snd

/-- The response of the rows to a path. -/
def resp (C : Fin (k + 1) → Mat r) (d : ℕ) : Mat r := hatOf S.ν s S.h (fun α l β => C l α β) d

theorem resp_le (C : Fin (k + 1) → Mat r) (d : ℕ) (α β : r) : |S.resp C d α β| ≤ S.h.L * S.h.L :=
  meanOf_le S.ν S.h0 S.h (fun α l β => C l α β) (g := fun y x x' => S.h.f1 α y x * S.h.f1 β y x') (fun y x x' => by
    rw [abs_mul]
    exact mul_le_mul (S.h.f1_le _ _ _) (S.h.f1_le _ _ _) (abs_nonneg _) S.h.L0) d

variable [MeasurableSpace r] [MeasurableSingletonClass r] {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1)

theorem off_nonneg (z z' : S.c.J × U) : 0 ≤ S.off C z z' := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

theorem dev_nonneg (E : Finset (Fin M)) (C : Fin (k + 1) → Mat r) : 0 ≤ S.dev E C := integral_nonneg fun _ => integral_nonneg fun _ => S.off_nonneg _ _

include hC in
/-- One entry of one row. -/
theorem row_entry (t : Sharp S.h) {E : Finset (Fin M)} {i : Fin M} (hi : i ∈ E) (α β : r) {F : (Fin 2 → U) → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) :
    |S.av E 2 (fun ω z => F (fun i => (z i).2) * (S.h.f1 α (ω.1.1 i) (S.input i ω (z 0)) * S.h.f1 β (ω.1.1 i) (S.input i ω (z 1)))) -
      S.av E 2 fun _ z => F (fun i => (z i).2) * S.resp C (S.c.dist (z 0).1 (z 1).1) α β| ≤ t.toll * (C₂ * S.dev E C) := by
  have h := S.row_test hC (n := 2) 0 1 hi (G := fun _ => 1) (C₁ := 1) (fun j => by simp) (fun π hπ j => rfl) mF hF (t.gauge α) (t.gauge β)
  have p := S.h.tone_pos
  have C20 : 0 ≤ C₂ := by
    obtain ⟨u⟩ := S.ρ.nonempty_of_neZero
    exact (abs_nonneg _).trans (hF fun _ => u)
  have m (d : ℕ) : meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => (t.gauge α).q y x * (t.gauge β).q y x') d = S.h.tone ^ 2 * S.resp C d α β := by
    rw [resp, hatOf, of_apply, meanOf, meanOf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change S.h.tone * _ * (S.h.tone * _) = _
    ring
  have av_mul (Φ : (((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) → (Fin 2 → S.c.J × U) → ℝ) : S.av E 2 (fun ω z => S.h.tone ^ 2 * Φ ω z) = S.h.tone ^ 2 * S.av E 2 Φ := by
    simp only [av, draws, integral_const_mul]
  have e1 : (fun ω (z : Fin 2 → S.c.J × U) => 1 * F (fun i => (z i).2) * ((t.gauge α).q (ω.1.1 i) (S.input i ω (z 0)) * (t.gauge β).q (ω.1.1 i) (S.input i ω (z 1)))) =
      fun ω z => S.h.tone ^ 2 * (F (fun i => (z i).2) * (S.h.f1 α (ω.1.1 i) (S.input i ω (z 0)) * S.h.f1 β (ω.1.1 i) (S.input i ω (z 1)))) := by
    funext ω z
    change _ * (S.h.tone * _ * (S.h.tone * _)) = _
    ring
  have e2 : (fun (_ : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) (z : Fin 2 → S.c.J × U) => 1 * F (fun i => (z i).2) *
      meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => (t.gauge α).q y x * (t.gauge β).q y x') (S.c.dist (z 0).1 (z 1).1)) =
      fun _ z => S.h.tone ^ 2 * (F (fun i => (z i).2) * S.resp C (S.c.dist (z 0).1 (z 1).1) α β) := by
    funext ω z
    rw [m]; ring
  rw [e1, e2, av_mul, av_mul, ← mul_sub, abs_mul, abs_of_pos (pow_pos p 2)] at h
  set G : ℝ := (S.h.L + (2 * (t.gauge α).R + 4 * (t.gauge α).R ^ 2) + (2 * (t.gauge β).R + 4 * (t.gauge β).R ^ 2)) ^ 2 * (Real.exp (8 * S.h.b) * S.dev E C) with hG
  have G0 : 0 ≤ G := mul_nonneg (sq_nonneg _) (mul_nonneg (Real.exp_pos _).le (S.dev_nonneg E C))
  have q : t.toll * (C₂ * S.dev E C) = (S.h.tone⁻¹) ^ 2 * (192 * (C₂ * G)) := by
    change _ = (S.h.tone⁻¹) ^ 2 * (192 * (C₂ * ((S.h.L + (2 * (S.h.L + t.K) + 4 * (S.h.L + t.K) ^ 2) + (2 * (S.h.L + t.K) + 4 * (S.h.L + t.K) ^ 2)) ^ 2 * (Real.exp (8 * S.h.b) * S.dev E C))))
    rw [Sharp.toll]; ring
  rw [q]
  have i1 : (S.h.tone⁻¹) ^ 2 * S.h.tone ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ p.ne', one_pow]
  have u := mul_le_mul_of_nonneg_left h (sq_nonneg S.h.tone⁻¹)
  rw [← mul_assoc, i1, one_mul] at u
  refine u.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
  have c0 : 0 ≤ C₂ * G := mul_nonneg C20 G0
  push_cast
  linarith

/-- The average of a function of the common depth. -/
theorem depth_av (h1 : ∀ i, s i < 1) (hm : StrictMono s) (E : Finset (Fin M)) (g : ℕ → ℝ) : S.av E 2 (fun _ z => g (S.c.dist (z 0).1 (z 1).1)) = ∫ x, g (passed s x) ∂uniform := by
  have top (i j : S.c.J) : S.c.dist i j ≤ k := Color.Schedule.height S.c.shape i j
  let g' : ℕ → ℝ := fun d => g (min d k)
  have b : ∀ d, |g' d| ≤ ∑ i ∈ Finset.range (k + 1), |g i| := fun d =>
    Finset.single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right d k)))
  obtain ⟨m, h⟩ := S.c.depth_free (σ := (Measure.pi fun _ : Fin M => S.ν).prod (gauss (Bench M a r Z))) (ρ := S.ρ) S.light S.h0 h1 hm (S.load E) (φ := fun _ => 1) measurable_const (B := 1) fun _ => by simp
  have m1 : m = 1 := by
    have h' := (h (fun _ => 1) ⟨1, fun _ => by simp⟩).1
    obtain ⟨Q, pQ, hQ⟩ := S.joint E 2
    have e : S.av E 2 (fun _ _ => 1 * 1) = ∫ _p, (1 * 1 : ℝ) ∂Q := hQ (fun _ _ => 1 * 1) measurable_const ⟨1, fun _ _ => by simp⟩
    have e' : S.av E 2 (fun _ _ => 1 * 1) = (∫ _x, (1:ℝ) ∂uniform) * m := h'
    rw [e] at e'
    simpa using e'.symm
  have t := (h g' ⟨_, b⟩).1
  rw [m1, mul_one] at t
  have e1 : (fun (_ : ((Fin M → Y) × (Bench M a r Z → ℝ)) × S.c.A) (z : Fin 2 → S.c.J × U) => g (S.c.dist (z 0).1 (z 1).1)) = fun _ z => g' (S.c.dist (z 0).1 (z 1).1) * 1 := by
    funext ω z; simp only [g', min_eq_left (top _ _), mul_one]
  have e2 (x : ℝ) : g' (passed s x) = g (passed s x) := by simp only [g', min_eq_left (passed_le s x)]
  rw [e1]
  simp only [← e2]
  exact t

/-- The average of a function of one state, with one or two draws. -/
theorem one_av (E : Finset (Fin M)) {φ : U → ℝ} (mφ : Measurable φ) : S.av E 1 (fun _ z => φ (z 0).2) = S.av E 2 fun _ z => φ (z 0).2 := by
  obtain ⟨y, -, hy⟩ := S.c.sway (ρ := S.ρ) S.light (S.load E) ((Measure.pi fun _ : Fin M => S.ν).prod (gauss (Bench M a r Z)))
  have ne := Rung.base_ne S.c (ρ := S.ρ)
  refine integral_congr_ae (hy.mono fun ω h => ?_)
  have pr : IsProbabilityMeasure ((S.c.base S.ρ).tilted (S.c.energy (S.H E) ω)) := isProbabilityMeasure_tilted h.int
  have g (n : ℕ) (l : Fin n) : ∫ z : Fin n → S.c.J × U, φ (z l).2 ∂(Measure.pi fun _ => (S.c.base S.ρ).tilted (S.c.energy (S.H E) ω)) = ∫ x, φ x.2 ∂(S.c.base S.ρ).tilted (S.c.energy (S.H E) ω) := by
    have e := measurePreserving_eval (fun _ : Fin n => (S.c.base S.ρ).tilted (S.c.energy (S.H E) ω)) l
    have j := integral_map (μ := Measure.pi fun _ : Fin n => (S.c.base S.ρ).tilted (S.c.energy (S.H E) ω)) (φ := fun z => z l) (measurable_pi_apply l).aemeasurable (f := fun x : S.c.J × U => φ x.2) (mφ.comp measurable_snd).aestronglyMeasurable
    have e' : (Measure.pi fun _ : Fin n => (S.c.base S.ρ).tilted (S.c.energy (S.H E) ω)).map (fun z => z l) = (S.c.base S.ρ).tilted (S.c.energy (S.H E) ω) := e.map_eq
    rw [e'] at j
    exact j.symm
  exact (g 1 0).trans (g 2 0).symm
/-- **The common depth is independent of each state.** -/
theorem depth_one (h1 : ∀ i, s i < 1) (hm : StrictMono s) (E : Finset (Fin M)) {φ : U → ℝ} (mφ : Measurable φ) {B : ℝ} (hφ : ∀ u, |φ u| ≤ B) :
    ∃ m : ℝ, S.av E 1 (fun _ z => φ (z 0).2) = m ∧ ∀ g : ℕ → ℝ, S.av E 2 (fun _ z => g (S.c.dist (z 0).1 (z 1).1) * φ (z 0).2) = (∫ x, g (passed s x) ∂uniform) * m ∧
      S.av E 2 (fun _ z => g (S.c.dist (z 0).1 (z 1).1) * φ (z 1).2) = (∫ x, g (passed s x) ∂uniform) * m := by
  have top (i j : S.c.J) : S.c.dist i j ≤ k := Color.Schedule.height S.c.shape i j
  obtain ⟨m, h⟩ := S.c.depth_free (σ := (Measure.pi fun _ : Fin M => S.ν).prod (gauss (Bench M a r Z))) (ρ := S.ρ) S.light S.h0 h1 hm (S.load E) mφ hφ
  refine ⟨m, ?_, fun g => ?_⟩
  · have h' : S.av E 2 (fun _ z => 1 * φ (z 0).2) = (∫ _x, (1:ℝ) ∂uniform) * m := (h (fun _ => 1) ⟨1, fun _ => by simp⟩).1
    rw [S.one_av E mφ]
    simpa using h'
  · let g' : ℕ → ℝ := fun d => g (min d k)
    have b : ∀ d, |g' d| ≤ ∑ i ∈ Finset.range (k + 1), |g i| := fun d =>
      Finset.single_le_sum (f := fun i => |g i|) (fun _ _ => abs_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (min_le_right d k)))
    have t := h g' ⟨_, b⟩
    have e1 (i j : S.c.J) : g' (S.c.dist i j) = g (S.c.dist i j) := by simp only [g', min_eq_left (top _ _)]
    have e2 (x : ℝ) : g' (passed s x) = g (passed s x) := by simp only [g', min_eq_left (passed_le s x)]
    simp only [e1, e2] at t
    exact t
end Band
end Projection.Gibbs
#print axioms Projection.Gibbs.Band.row_entry
#print axioms Projection.Gibbs.Band.depth_av
#print axioms Projection.Gibbs.Band.one_av
