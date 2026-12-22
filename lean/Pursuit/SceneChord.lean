import Pursuit.SceneFlow
/-! **The derivative of the pressure with the rows replaced by their means.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)
variable [MeasurableSpace r] [MeasurableSingletonClass r] {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1)

include hC in
/-- One entry of one row, for two states. -/
theorem row_two (t : Sharp S.h) {E : Finset (Fin M)} {i : Fin M} (hi : i ∈ E) (α β : r) {g : ℕ → ℝ} {C₁ : ℝ} (hg : ∀ d, |g d| ≤ C₁) {F : (Fin 2 → St N r) → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) :
    |S.av E 2 (fun ω z => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * (S.h.f1 α (ω.1.1 i) (S.input i ω (z 0)) * S.h.f1 β (ω.1.1 i) (S.input i ω (z 1)))) -
      S.av E 2 fun _ z => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * S.hat C (S.c.dist (z 0).1 (z 1).1) α β| ≤ t.toll * (C₁ * C₂ * S.dev E C) := by
  have h := S.row_test hC (n := 2) 0 1 hi (G := fun j => g (S.c.dist (j 0) (j 1))) (fun j => hg _) (fun π hπ j => by simp only [hπ]) mF hF (t.gauge α) (t.gauge β)
  have p := S.h.tone_pos
  have m (d : ℕ) : meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => (t.gauge α).q y x * (t.gauge β).q y x') d = S.h.tone ^ 2 * S.hat C d α β := by
    rw [hat, of_apply, meanOf, meanOf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change S.h.tone * _ * (S.h.tone * _) = _
    ring
  have av_mul (Φ : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) → (Fin 2 → S.c.J × St N r) → ℝ) : S.av E 2 (fun ω z => S.h.tone ^ 2 * Φ ω z) = S.h.tone ^ 2 * S.av E 2 Φ := by
    simp only [av, draws, integral_const_mul]
  have e1 : (fun ω (z : Fin 2 → S.c.J × St N r) => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * ((t.gauge α).q (ω.1.1 i) (S.input i ω (z 0)) * (t.gauge β).q (ω.1.1 i) (S.input i ω (z 1)))) =
      fun ω z => S.h.tone ^ 2 * (g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * (S.h.f1 α (ω.1.1 i) (S.input i ω (z 0)) * S.h.f1 β (ω.1.1 i) (S.input i ω (z 1)))) := by
    funext ω z
    change _ * (S.h.tone * _ * (S.h.tone * _)) = _
    ring
  have e2 : (fun (_ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z : Fin 2 → S.c.J × St N r) => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) *
      meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => (t.gauge α).q y x * (t.gauge β).q y x') (S.c.dist (z 0).1 (z 1).1)) =
      fun _ z => S.h.tone ^ 2 * (g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * S.hat C (S.c.dist (z 0).1 (z 1).1) α β) := by
    funext ω z
    rw [m]; ring
  rw [e1, e2, av_mul, av_mul, ← mul_sub, abs_mul, abs_of_pos (pow_pos p 2)] at h
  obtain ⟨ω₀⟩ := S.noise.nonempty_of_neZero
  obtain ⟨u₀⟩ := S.ρ.nonempty_of_neZero
  have D0 : 0 ≤ S.dev E C := integral_nonneg fun ω => integral_nonneg fun z => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have c1 : 0 ≤ C₁ := (abs_nonneg _).trans (hg 0)
  have c2 : 0 ≤ C₂ := (abs_nonneg _).trans (hF fun _ => u₀)
  set K : ℝ := C₁ * C₂ * ((S.h.L + (2 * (S.h.L + t.K) + 4 * (S.h.L + t.K) ^ 2) + (2 * (S.h.L + t.K) + 4 * (S.h.L + t.K) ^ 2)) ^ 2 * (Real.exp (8 * S.h.b) * S.dev E C)) with hK
  have K0 : 0 ≤ K := by positivity
  have h' : S.h.tone ^ 2 * |S.av E 2 (fun ω z => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * (S.h.f1 α (ω.1.1 i) (S.input i ω (z 0)) * S.h.f1 β (ω.1.1 i) (S.input i ω (z 1)))) -
      S.av E 2 fun _ z => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * S.hat C (S.c.dist (z 0).1 (z 1).1) α β| ≤ 192 * K := by
    refine h.trans ?_
    change 16 * ((2:ℕ):ℝ) * (((2:ℕ):ℝ) + 1) * K ≤ _
    push_cast; nlinarith
  have q : t.toll * (C₁ * C₂ * S.dev E C) = (S.h.tone⁻¹) ^ 2 * (192 * K) := by rw [Sharp.toll, hK]; ring
  rw [q]
  have i1 : (S.h.tone⁻¹) ^ 2 * S.h.tone ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ p.ne', one_pow]
  have := mul_le_mul_of_nonneg_left h' (sq_nonneg S.h.tone⁻¹)
  rwa [← mul_assoc, i1, one_mul] at this

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

/-- The term of a pair with the rows replaced by their means. -/
def tie (E : Finset (Fin M)) (C : Fin (k + 1) → Mat r) (d : ℕ) (R : Mat r) : ℝ :=
  (E.card / N : ℝ) * ((S.hat C d)ᵀ * (R - trail S.P.B d)).trace - (trail S.P.A d * R).trace

theorem two_dist (g : ℕ → ℝ) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => g (S.c.dist (p.2 0).1 (p.2 1).1) := by
  have a (b : Fin 2) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => (p.2 b).1 := ((measurable_pi_apply b).comp measurable_snd).fst
  exact (measurable_of_countable fun q : S.c.J × S.c.J => g (S.c.dist q.1 q.2)).comp ((a 0).prodMk (a 1))

theorem two_lap (α β : r) : Measurable fun q : Fin 2 → St N r => ((fr (q 0))ᵀ * fr (q 1)) α β := by
  simp only [mul_apply, transpose_apply]
  exact Finset.measurable_fun_sum _ fun a _ => ((fr_meas a α).comp (measurable_pi_apply 0)).mul ((fr_meas a β).comp (measurable_pi_apply 1))

theorem two_slope (E : Finset (Fin M)) (i : Fin M) (α : r) (b : Fin 2) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => S.h.f1 α (p.1.1.1 i) (S.input i p.1 (p.2 b)) := by
  have u : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => (p.1, p.2 b) := measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd)
  have a := ((S.plain E).inp_at S.c i).comp u
  have a' : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => S.input i p.1 (p.2 b) := a
  have y : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => p.1.1.1 i := (measurable_pi_apply i).comp measurable_fst.fst.fst
  have h := (S.h.f1_meas α).comp (y.prodMk a')
  exact h

theorem trail_entry {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (d : ℕ) (α β : r) : |trail C d α β| ≤ 1 := by
  have h := meet_le (ι := Site 0 0 r Unit) d (Rig.ghost 0 0 r Unit C α) (Rig.ghost 0 0 r Unit C β) (v := 1) (by rw [Rig.ghost_meet, trail_top, hC, one_apply_eq]) (by rw [Rig.ghost_meet, trail_top, hC, one_apply_eq])
  rwa [Rig.ghost_meet] at h

set_option maxHeartbeats 1000000 in
include hC in
/-- **All rows are replaced in the derivative.** -/
theorem chord_near (hN : 0 < N) (t : Sharp S.h) (E : Finset (Fin M)) :
    |S.av E 2 (fun ω z => S.chord E ω (z 0) (z 1)) - N * S.av E 2 fun _ z => S.tie E C (S.c.dist (z 0).1 (z 1).1) ((fr (z 0).2)ᵀ * fr (z 1).2)| ≤
      E.card * (Fintype.card r * (Fintype.card r * (t.toll * (2 * S.dev E C)))) := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have L0 := S.h.L0
  obtain ⟨Q, hQ, av⟩ := S.joint E 2
  let Rr : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) → Mat r := fun p => (fr (p.2 0).2)ᵀ * fr (p.2 1).2
  let dd : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) → ℕ := fun p => S.c.dist (p.2 0).1 (p.2 1).1
  have snd' : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => fun i => (p.2 i).2 := measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).snd
  have mR (α β : r) : Measurable fun p => Rr p α β := (two_lap α β).comp snd'
  have bR (p) (α β : r) : |Rr p α β| ≤ 1 := (entry_le _ α β).trans (overlap_norm (fr_unit _) (fr_unit _))
  have mi (i : Fin M) (α : r) (b : Fin 2) := S.two_slope E i α b
  have bt (d : ℕ) (α β : r) : |trail S.P.B d α β| ≤ 1 := trail_entry S.P.full d α β
  have bd {Φ : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) → ℝ} (m : Measurable Φ) {K : ℝ} (hK : ∀ p, |Φ p| ≤ K) : Integrable Φ Q :=
    Integrable.of_bound m.aestronglyMeasurable K (Eventually.of_forall hK)
  have mh (α β : r) : Measurable fun p => S.hat C (dd p) α β := S.two_dist fun d => S.hat C d α β
  have mB (α β : r) : Measurable fun p => trail S.P.B (dd p) α β := S.two_dist fun d => trail S.P.B d α β
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ p, |(trail S.P.A (dd p) * Rr p).trace| ≤ T := by
    have fin : ∃ T : ℝ, ∀ d ≤ k, ‖trail S.P.A d‖ ≤ T := by
      refine ⟨∑ d ∈ Finset.range (k + 1), ‖trail S.P.A d‖, fun d hd => ?_⟩
      exact Finset.single_le_sum (f := fun d => ‖trail S.P.A d‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    obtain ⟨T, hT⟩ := fin
    refine ⟨Fintype.card r * (T * 1), fun p => (trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _))⟩
    have q := hT _ (Stir.top_le S.c (p.2 0).1 (p.2 1).1)
    exact mul_le_mul q (overlap_norm (fr_unit _) (fr_unit _)) (norm_nonneg _) ((norm_nonneg _).trans q)
  have mt : Measurable fun p => (trail S.P.A (dd p) * Rr p).trace := by
    simp only [trace, diag_apply, mul_apply (M := trail _ _)]
    exact Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (S.two_dist (fun d => trail S.P.A d α β)).mul (mR β α)
  -- the entries, in two parts
  let f1 : Fin M → r → r → (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) → ℝ := fun i α β p => S.h.f1 α (p.1.1.1 i) (S.input i p.1 (p.2 0)) * S.h.f1 β (p.1.1.1 i) (S.input i p.1 (p.2 1))
  have m1 (i α β) : Measurable (f1 i α β) := (mi i α 0).mul (mi i β 1)
  have b1 (i α β p) : |f1 i α β p| ≤ S.h.L * S.h.L := by
    simp only [f1, abs_mul]; exact mul_le_mul (S.h.f1_le _ _ _) (S.h.f1_le _ _ _) (abs_nonneg _) L0
  let f : Fin M → r → r → (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) → ℝ := fun i α β p => 1 * Rr p α β * f1 i α β p - trail S.P.B (dd p) α β * 1 * f1 i α β p
  let f' : r → r → (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) → ℝ := fun α β p => 1 * Rr p α β * S.hat C (dd p) α β - trail S.P.B (dd p) α β * 1 * S.hat C (dd p) α β
  have g1 (i α β) : Measurable fun p => 1 * Rr p α β * f1 i α β p := ((mR α β).const_mul 1).mul (m1 i α β)
  have g2 (i α β) : Measurable fun p => trail S.P.B (dd p) α β * 1 * f1 i α β p := ((mB α β).mul_const 1).mul (m1 i α β)
  have g3 (α β) : Measurable fun p => 1 * Rr p α β * S.hat C (dd p) α β := ((mR α β).const_mul 1).mul (mh α β)
  have g4 (α β) : Measurable fun p => trail S.P.B (dd p) α β * 1 * S.hat C (dd p) α β := ((mB α β).mul_const 1).mul (mh α β)
  have c1 {x y a : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ a) : |1 * x * y| ≤ 1 * a := by rw [one_mul, abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) zero_le_one
  have c2 {x y a : ℝ} (hx : |x| ≤ 1) (hy : |y| ≤ a) : |x * 1 * y| ≤ 1 * a := by rw [mul_one, abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) zero_le_one
  have k1 (i α β p) := c1 (bR p α β) (b1 i α β p)
  have k2 (i α β p) := c2 (bt (dd p) α β) (b1 i α β p)
  have k3 (α β p) := c1 (bR p α β) (S.hat_le C (dd p) α β)
  have k4 (α β p) := c2 (bt (dd p) α β) (S.hat_le C (dd p) α β)
  have If (i α β) : Integrable (f i α β) Q := (bd (g1 i α β) (k1 i α β)).sub (bd (g2 i α β) (k2 i α β))
  have If' (α β) : Integrable (f' α β) Q := (bd (g3 α β) (k3 α β)).sub (bd (g4 α β) (k4 α β))
  let w : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) → ℝ := fun p => -(N * (trail S.P.A (dd p) * Rr p).trace)
  have mw : Measurable w := (mt.const_mul _).neg
  have bw (p) : |w p| ≤ N * T := by rw [abs_neg, abs_mul, abs_of_pos N0]; exact mul_le_mul_of_nonneg_left (hT p) N0.le
  have e1 : (fun p => S.chord E p.1 (p.2 0) (p.2 1)) = fun p => 1 * ∑ i ∈ E, ∑ α, ∑ β, f i α β p + (w p + (fun _ => (0:ℝ)) p) := by
    funext p
    rw [chord, one_mul, add_zero, sub_eq_add_neg]
    congr 1
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [f, f1, Rr, dd]; ring
  have e2 : (fun p => N * S.tie E C (dd p) (Rr p)) = fun p => 1 * ∑ _i ∈ E, ∑ α, ∑ β, f' α β p + w p := by
    funext p
    have tr : ((S.hat C (dd p))ᵀ * (Rr p - trail S.P.B (dd p))).trace = ∑ α, ∑ β, f' α β p := by
      simp only [trace, diag_apply, mul_apply (M := (S.hat C (dd p))ᵀ), transpose_apply, Matrix.sub_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by simp only [f']; ring
    rw [tie, tr, Finset.sum_const, nsmul_eq_mul]
    simp only [w]
    field_simp
    ring
  have mc : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => S.chord E p.1 (p.2 0) (p.2 1) := by
    rw [e1]
    exact ((Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (g1 i α β).sub (g2 i α β)).const_mul _).add (mw.add measurable_const)
  have mc' : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 2 → S.c.J × St N r) => N * S.tie E C (dd p) (Rr p) := by
    rw [e2]
    exact ((Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (g3 α β).sub (g4 α β)).const_mul _).add mw
  have bnd4 {f : Fin M → r → r → ℝ} {K : ℝ} (h : ∀ i α β, |f i α β| ≤ K) : |1 * ∑ i ∈ E, ∑ α, ∑ β, f i α β| ≤ E.card * (Fintype.card r * (Fintype.card r * K)) := by
    rw [one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => h i α β))).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have bf (i α β p) : |f i α β p| ≤ 1 * (S.h.L * S.h.L) + 1 * (S.h.L * S.h.L) := (abs_sub _ _).trans (add_le_add (k1 i α β p) (k2 i α β p))
  have bf' (α β p) : |f' α β p| ≤ 1 * (S.h.L * S.h.L) + 1 * (S.h.L * S.h.L) := (abs_sub _ _).trans (add_le_add (k3 α β p) (k4 α β p))
  have a1 : S.av E 2 (fun ω z => S.chord E ω (z 0) (z 1)) = ∫ p, (1 * ∑ i ∈ E, ∑ α, ∑ β, f i α β p + (w p + (fun _ => (0:ℝ)) p)) ∂Q := by
    rw [av (fun ω z => S.chord E ω (z 0) (z 1)) mc ⟨E.card * (Fintype.card r * (Fintype.card r * (1 * (S.h.L * S.h.L) + 1 * (S.h.L * S.h.L)))) + (N * T + 0), fun ω z => ?_⟩]
    · exact congrArg (fun f => ∫ p, f p ∂Q) e1
    · refine (le_of_eq (congrArg abs (congrFun e1 (ω, z)))).trans ((abs_add_le _ _).trans (add_le_add (bnd4 fun i α β => bf i α β _) ((abs_add_le _ _).trans (add_le_add (bw _) abs_zero.le))))
  have a2 : N * S.av E 2 (fun _ z => S.tie E C (S.c.dist (z 0).1 (z 1).1) ((fr (z 0).2)ᵀ * fr (z 1).2)) = ∫ p, (1 * ∑ _i ∈ E, ∑ α, ∑ β, f' α β p + w p) ∂Q := by
    have x : N * S.av E 2 (fun _ z => S.tie E C (S.c.dist (z 0).1 (z 1).1) ((fr (z 0).2)ᵀ * fr (z 1).2)) = S.av E 2 (fun _ z => N * S.tie E C (S.c.dist (z 0).1 (z 1).1) ((fr (z 0).2)ᵀ * fr (z 1).2)) := by
      simp only [Scene.av, draws, integral_const_mul]
    rw [x, av (fun _ z => N * S.tie E C (S.c.dist (z 0).1 (z 1).1) ((fr (z 0).2)ᵀ * fr (z 1).2)) mc' ⟨E.card * (Fintype.card r * (Fintype.card r * (1 * (S.h.L * S.h.L) + 1 * (S.h.L * S.h.L)))) + N * T, fun ω z => ?_⟩]
    · exact congrArg (fun f => ∫ p, f p ∂Q) e2
    · refine (le_of_eq (congrArg abs (congrFun e2 (ω, z)))).trans ((abs_add_le _ _).trans (add_le_add (bnd4 (f := fun _ α β => f' α β (ω, z)) fun i α β => bf' α β _) (bw _)))
  have one (i) (hi : i ∈ E) (α β : r) : |∫ p, f i α β p ∂Q - ∫ p, f' α β p ∂Q| ≤ t.toll * (2 * S.dev E C) := by
    have h1 := S.row_two hC t hi α β (g := fun _ => 1) (C₁ := 1) (fun _ => abs_one.le) (two_lap (N := N) α β) (C₂ := 1) fun q => (entry_le _ α β).trans (overlap_norm (fr_unit _) (fr_unit _))
    have h2 := S.row_two hC t hi α β (g := fun d => trail S.P.B d α β) (C₁ := 1) (fun d => bt d α β) (F := fun _ => 1) measurable_const (C₂ := 1) fun _ => abs_one.le
    rw [av (fun ω z => 1 * Rr (ω, z) α β * f1 i α β (ω, z)) (g1 i α β) ⟨_, fun ω z => k1 i α β (ω, z)⟩, av (fun ω z => 1 * Rr (ω, z) α β * S.hat C (dd (ω, z)) α β) (g3 α β) ⟨_, fun ω z => k3 α β (ω, z)⟩] at h1
    rw [av (fun ω z => trail S.P.B (dd (ω, z)) α β * 1 * f1 i α β (ω, z)) (g2 i α β) ⟨_, fun ω z => k2 i α β (ω, z)⟩, av (fun ω z => trail S.P.B (dd (ω, z)) α β * 1 * S.hat C (dd (ω, z)) α β) (g4 α β) ⟨_, fun ω z => k4 α β (ω, z)⟩] at h2
    have i1 : ∫ p, f i α β p ∂Q = _ := integral_sub (bd (g1 i α β) (k1 i α β)) (bd (g2 i α β) (k2 i α β))
    have i2 : ∫ p, f' α β p ∂Q = _ := integral_sub (bd (g3 α β) (k3 α β)) (bd (g4 α β) (k4 α β))
    rw [i1, i2, sub_sub_sub_comm]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq (by ring)))
  rw [a1, a2]
  refine (swap_rows E If If' (bd mw bw) (integrable_const _) zero_le_one le_rfl one (K' := 0) fun p => abs_zero.le).trans (le_of_eq (add_zero _))
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.row_two
#print axioms Projection.Gibbs.Scene.chord_near
