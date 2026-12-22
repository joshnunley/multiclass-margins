import Pursuit.SceneTangent
/-! **The tangent identity with the rows replaced by their means.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Clock.Bulk

/-- The cost of the replacement of one row. -/
def Sharp.toll {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] {h : Pot Y κ} (t : Sharp h) : ℝ :=
  (h.tone⁻¹) ^ 2 * (192 * ((h.L + (2 * (h.L + t.K) + 4 * (h.L + t.K) ^ 2) + (2 * (h.L + t.K) + 4 * (h.L + t.K) ^ 2)) ^ 2 * Real.exp (8 * h.b)))

theorem Sharp.toll_nonneg {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] {h : Pot Y κ} (t : Sharp h) : 0 ≤ t.toll := by unfold Sharp.toll; positivity

/-- Integrals of finite sums of bounded functions, with one replacement at a time. -/
theorem swap_rows {Ω : Type} [MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q] {I r : Type} [Fintype r] (E : Finset I) {f : I → r → r → Ω → ℝ} {f' : r → r → Ω → ℝ} {w v : Ω → ℝ}
    (If : ∀ i α β, Integrable (f i α β) Q) (If' : ∀ α β, Integrable (f' α β) Q) (Iw : Integrable w Q) (Iv : Integrable v Q) {a K K' : ℝ} (a0 : 0 ≤ a) (a1 : a ≤ 1)
    (h : ∀ i ∈ E, ∀ α β, |∫ p, f i α β p ∂Q - ∫ p, f' α β p ∂Q| ≤ K) (hv : ∀ p, |v p| ≤ K') :
    |∫ p, (a * ∑ i ∈ E, ∑ α, ∑ β, f i α β p + (w p + v p)) ∂Q - ∫ p, (a * ∑ _i ∈ E, ∑ α, ∑ β, f' α β p + w p) ∂Q| ≤ E.card * (Fintype.card r * (Fintype.card r * K)) + K' := by
  have s1 : ∫ p, ∑ i ∈ E, ∑ α, ∑ β, f i α β p ∂Q = ∑ i ∈ E, ∑ α, ∑ β, ∫ p, f i α β p ∂Q := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => If i α β]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => If i α β]
    exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun β _ => If i α β
  have s2 : ∫ p, ∑ _i ∈ E, ∑ α, ∑ β, f' α β p ∂Q = ∑ _i ∈ E, ∑ α, ∑ β, ∫ p, f' α β p ∂Q := by
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => If' α β]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => If' α β]
    exact Finset.sum_congr rfl fun α _ => integral_finsetSum _ fun β _ => If' α β
  have I1 : Integrable (fun p => ∑ i ∈ E, ∑ α, ∑ β, f i α β p) Q := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => If i α β
  have I2 : Integrable (fun p => ∑ _i ∈ E, ∑ α, ∑ β, f' α β p) Q := integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun β _ => If' α β
  have j1 : ∫ p, (a * ∑ i ∈ E, ∑ α, ∑ β, f i α β p + (w p + v p)) ∂Q = a * ∑ i ∈ E, ∑ α, ∑ β, ∫ p, f i α β p ∂Q + (∫ p, w p ∂Q + ∫ p, v p ∂Q) := by
    have q : ∫ p, (w p + v p) ∂Q = ∫ p, w p ∂Q + ∫ p, v p ∂Q := integral_add Iw Iv
    have q' : Integrable (fun p => w p + v p) Q := Iw.add Iv
    rw [integral_add (I1.const_mul _) q', q, integral_const_mul, s1]
  have j2 : ∫ p, (a * ∑ _i ∈ E, ∑ α, ∑ β, f' α β p + w p) ∂Q = a * ∑ _i ∈ E, ∑ α, ∑ β, ∫ p, f' α β p ∂Q + ∫ p, w p ∂Q := by
    rw [integral_add (I2.const_mul _) Iw, integral_const_mul, s2]
  have fin : ∫ p, (a * ∑ i ∈ E, ∑ α, ∑ β, f i α β p + (w p + v p)) ∂Q - ∫ p, (a * ∑ _i ∈ E, ∑ α, ∑ β, f' α β p + w p) ∂Q =
      a * ∑ i ∈ E, ∑ α, ∑ β, (∫ p, f i α β p ∂Q - ∫ p, f' α β p ∂Q) + ∫ p, v p ∂Q := by
    rw [j1, j2]
    simp only [Finset.sum_sub_distrib]; ring
  rw [fin]
  have b : |∑ i ∈ E, ∑ α, ∑ β, (∫ p, f i α β p ∂Q - ∫ p, f' α β p ∂Q)| ≤ E.card * (Fintype.card r * (Fintype.card r * K)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => h i hi α β))).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul, abs_of_nonneg a0]
    exact (mul_le_mul a1 b (abs_nonneg _) zero_le_one).trans (one_mul _).le
  · have := norm_integral_le_of_norm_le_const (μ := Q) (f := v) (C := K') (Eventually.of_forall hv)
    rwa [probReal_univ, mul_one] at this

namespace Scene
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} {M N : ℕ} {X Y J : Type} [Fintype X] [MeasurableSpace Y] [Fintype J] [DecidableEq J]
  (S : Scene r s M N X Y J)

/-- The mean product of two first derivatives on the tree. -/
def hat (C : Fin (k + 1) → Mat r) (d : ℕ) : Mat r := of fun α β => meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => S.h.f1 α y x * S.h.f1 β y x') d

/-- The path in front of the overlaps in the tangent identity. -/
def tug (E : Finset (Fin M)) (C : Fin (k + 1) → Mat r) (d : ℕ) : Mat r := (Real.sin S.θ ^ 2 * (E.card / N)) • (S.hat C d)ᵀ + Real.cos S.θ ^ 2 • trail S.P.A d

/-- The total size of the perturbations. -/
def wave : ℝ := ∑ j, S.x j ^ 2 * (S.bulk j * steep (S.l j))

theorem wave_nonneg : 0 ≤ S.wave := Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (mul_nonneg (S.bulk_pos j).le (steep_nonneg _))

theorem ripple_le (h1 : ∀ i, s i < 1) (d : ℕ) {R : Mat r} (hR : ‖R‖ ≤ 1) (T : Mat r) : |S.ripple d R T| ≤ S.wave * ‖T‖ := by
  rw [ripple, wave, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  have c0 : 0 ≤ code s d ^ trees (S.l j) := pow_nonneg (code_nonneg S.h0 d) _
  have c1 : code s d ^ trees (S.l j) ≤ 1 := pow_le_one₀ (code_nonneg S.h0 d) (code_le h1 d)
  have f : |fderiv ℝ (spins (S.l j)) R T| ≤ steep (S.l j) * ‖T‖ := by
    have := (fderiv ℝ (spins (S.l j)) R).le_opNorm T
    exact this.trans (mul_le_mul_of_nonneg_right (steep_le _ hR) (norm_nonneg _))
  rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_pos (S.bulk_pos j), abs_of_nonneg c0, mul_assoc, mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (S.bulk_pos j).le) (sq_nonneg _)
  exact (mul_le_mul c1 f (abs_nonneg _) zero_le_one).trans (one_mul _).le

/-- The average as an integral. -/
theorem joint (E : Finset (Fin M)) (n : ℕ) : ∃ Q : Measure ((((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin n → S.c.J × St N r)), IsProbabilityMeasure Q ∧
    ∀ Φ : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) → (Fin n → S.c.J × St N r) → ℝ, Measurable (Function.uncurry Φ) → (∃ K, ∀ ω z, |Φ ω z| ≤ K) → S.av E n Φ = ∫ p, Φ p.1 p.2 ∂Q := by
  obtain ⟨Q, hQ, h⟩ := (S.plain E).joint S.c (Measure.pi fun _ : Fin M => S.ν) S.ρ n
  exact ⟨Q, hQ, fun Φ m b => by rw [← h Φ m b, S.plain_av]⟩

section measurability
variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

/-- The three frames. -/
theorem three_meas (b : Fin 3) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => (fr (p.2 0).2, (fr (p.2 1).2, fr (p.2 b).2)) := by
  have a (b : Fin 3) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => fr (p.2 b).2 := fr_all.comp ((measurable_pi_apply b).comp measurable_snd).snd
  exact (a 0).prodMk ((a 1).prodMk (a b))

theorem veer_cont (e : Mat r) : Continuous fun q : Matrix (Fin N) r ℝ × (Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ) => veer e q.1 q.2.1 q.2.2 :=
  continuous_const.matrix_mul (((continuous_snd.fst.matrix_transpose).matrix_mul continuous_snd.snd).sub
    ((continuous_snd.fst.matrix_transpose.matrix_mul continuous_fst).matrix_mul (continuous_fst.matrix_transpose.matrix_mul continuous_snd.snd)))

theorem dist_meas {T : Type} [TopologicalSpace T] [MeasurableSpace T] [BorelSpace T] (g : ℕ → T) (b : Fin 3) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => g (S.c.dist (p.2 0).1 (p.2 b).1) := by
  have a (b : Fin 3) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => (p.2 b).1 := ((measurable_pi_apply b).comp measurable_snd).fst
  exact (measurable_of_countable fun q : S.c.J × S.c.J => g (S.c.dist q.1 q.2)).comp ((a 0).prodMk (a b))

theorem veer_meas (e : Mat r) (b : Fin 3) (α β : r) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => veer e (fr (p.2 0).2) (fr (p.2 1).2) (fr (p.2 b).2) α β := by
  have c : Continuous fun q : Matrix (Fin N) r ℝ × (Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ) => veer e q.1 q.2.1 q.2.2 α β := (veer_cont e).matrix_elem α β
  have h := c.measurable.comp (S.three_meas b)
  simp only [Function.comp_def] at h
  exact h

theorem veer_three (e : Mat r) (b : Fin 3) (α β : r) : Measurable fun q : Fin 3 → St N r => veer e (fr (q 0)) (fr (q 1)) (fr (q b)) α β := by
  have c : Continuous fun q : Matrix (Fin N) r ℝ × (Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ) => veer e q.1 q.2.1 q.2.2 α β := (veer_cont e).matrix_elem α β
  have a (b : Fin 3) : Measurable fun q : Fin 3 → St N r => fr (q b) := fr_all.comp (measurable_pi_apply b)
  have h := c.measurable.comp ((a 0).prodMk ((a 1).prodMk (a b)))
  simp only [Function.comp_def] at h
  exact h

theorem slope_meas (E : Finset (Fin M)) (i : Fin M) (α : r) (b : Fin 3) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => S.h.f1 α (p.1.1.1 i) (S.input i p.1 (p.2 b)) := by
  have u : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => (p.1, p.2 b) := measurable_fst.prodMk ((measurable_pi_apply b).comp measurable_snd)
  have a := ((S.plain E).inp_at S.c i).comp u
  have a' : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => S.input i p.1 (p.2 b) := a
  have y : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => p.1.1.1 i := (measurable_pi_apply i).comp measurable_fst.fst.fst
  have h := (S.h.f1_meas α).comp (y.prodMk a')
  exact h

theorem ripple_meas (e : Mat r) (b : Fin 3) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) =>
    S.ripple (S.c.dist (p.2 0).1 (p.2 b).1) ((fr (p.2 0).2)ᵀ * fr (p.2 b).2) (veer e (fr (p.2 0).2) (fr (p.2 1).2) (fr (p.2 b).2)) := by
  refine Finset.measurable_fun_sum _ fun j _ => Measurable.const_mul (Measurable.const_mul (Measurable.mul (S.dist_meas (fun d => code s d ^ trees (S.l j)) b) ?_) _) _
  have c : Continuous fun q : Matrix (Fin N) r ℝ × (Matrix (Fin N) r ℝ × Matrix (Fin N) r ℝ) => fderiv ℝ (spins (S.l j)) (q.1ᵀ * q.2.2) (veer e q.1 q.2.1 q.2.2) :=
    (((spins_smooth (S.l j)).continuous_fderiv one_ne_zero).comp (continuous_fst.matrix_transpose.matrix_mul continuous_snd.snd)).clm_apply (veer_cont e)
  have h := c.measurable.comp (S.three_meas b)
  simp only [Function.comp_def] at h
  exact h
end measurability

variable [MeasurableSpace r] [MeasurableSingletonClass r] {C : Fin (k + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1)

include hC in
/-- One entry of one row. -/
theorem row_entry (t : Sharp S.h) {E : Finset (Fin M)} {i : Fin M} (hi : i ∈ E) (α β : r) (b : Fin 3) {g : ℕ → ℝ} {C₁ : ℝ} (hg : ∀ d, |g d| ≤ C₁) {F : (Fin 3 → St N r) → ℝ} (mF : Measurable F) {C₂ : ℝ} (hF : ∀ q, |F q| ≤ C₂) :
    |S.av E 3 (fun ω z => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * (S.h.f1 α (ω.1.1 i) (S.input i ω (z 0)) * S.h.f1 β (ω.1.1 i) (S.input i ω (z b)))) -
      S.av E 3 fun _ z => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * S.hat C (S.c.dist (z 0).1 (z b).1) α β| ≤ t.toll * (C₁ * C₂ * S.dev E C) := by
  have h := S.row_test hC (n := 3) 0 b hi (G := fun j => g (S.c.dist (j 0) (j 1))) (fun j => hg _) (fun π hπ j => by simp only [hπ]) mF hF (t.gauge α) (t.gauge β)
  have p := S.h.tone_pos
  have m (d : ℕ) : meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => (t.gauge α).q y x * (t.gauge β).q y x') d = S.h.tone ^ 2 * S.hat C d α β := by
    rw [hat, of_apply, meanOf, meanOf, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    change S.h.tone * _ * (S.h.tone * _) = _
    ring
  have av_mul (Φ : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) → (Fin 3 → S.c.J × St N r) → ℝ) : S.av E 3 (fun ω z => S.h.tone ^ 2 * Φ ω z) = S.h.tone ^ 2 * S.av E 3 Φ := by
    simp only [av, draws, integral_const_mul]
  have e1 : (fun ω (z : Fin 3 → S.c.J × St N r) => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * ((t.gauge α).q (ω.1.1 i) (S.input i ω (z 0)) * (t.gauge β).q (ω.1.1 i) (S.input i ω (z b)))) =
      fun ω z => S.h.tone ^ 2 * (g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * (S.h.f1 α (ω.1.1 i) (S.input i ω (z 0)) * S.h.f1 β (ω.1.1 i) (S.input i ω (z b)))) := by
    funext ω z
    change _ * (S.h.tone * _ * (S.h.tone * _)) = _
    ring
  have e2 : (fun (_ : ((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) (z : Fin 3 → S.c.J × St N r) => g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) *
      meanOf S.ν s S.h (fun α l β => C l α β) (fun y x x' => (t.gauge α).q y x * (t.gauge β).q y x') (S.c.dist (z 0).1 (z b).1)) =
      fun _ z => S.h.tone ^ 2 * (g (S.c.dist (z 0).1 (z 1).1) * F (fun i => (z i).2) * S.hat C (S.c.dist (z 0).1 (z b).1) α β) := by
    funext ω z
    rw [m]; ring
  rw [e1, e2, av_mul, av_mul, ← mul_sub, abs_mul, abs_of_pos (pow_pos p 2)] at h
  have q : t.toll * (C₁ * C₂ * S.dev E C) = (S.h.tone⁻¹) ^ 2 * (16 * ((3:ℕ):ℝ) * (((3:ℕ):ℝ) + 1) * (C₁ * C₂ * ((S.h.L + (2 * (t.gauge α).R + 4 * (t.gauge α).R ^ 2) + (2 * (t.gauge β).R + 4 * (t.gauge β).R ^ 2)) ^ 2 * (Real.exp (8 * S.h.b) * S.dev E C)))) := by
    change _ = (S.h.tone⁻¹) ^ 2 * (16 * ((3:ℕ):ℝ) * (((3:ℕ):ℝ) + 1) * (C₁ * C₂ * ((S.h.L + (2 * (S.h.L + t.K) + 4 * (S.h.L + t.K) ^ 2) + (2 * (S.h.L + t.K) + 4 * (S.h.L + t.K) ^ 2)) ^ 2 * (Real.exp (8 * S.h.b) * S.dev E C))))
    rw [Sharp.toll]; push_cast; ring
  rw [q]
  have i1 : (S.h.tone⁻¹) ^ 2 * S.h.tone ^ 2 = 1 := by rw [← mul_pow, inv_mul_cancel₀ p.ne', one_pow]
  have := mul_le_mul_of_nonneg_left h (sq_nonneg S.h.tone⁻¹)
  rwa [← mul_assoc, i1, one_mul] at this

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

theorem hat_le (C : Fin (k + 1) → Mat r) (d : ℕ) (α β : r) : |S.hat C d α β| ≤ S.h.L * S.h.L := by
  exact meanOf_le S.ν S.h0 S.h (fun α l β => C l α β) (g := fun y x x' => S.h.f1 α y x * S.h.f1 β y x') (fun y x x' => by
    rw [abs_mul]
    exact mul_le_mul (S.h.f1_le _ _ _) (S.h.f1_le _ _ _) (abs_nonneg _) S.h.L0) d

set_option maxHeartbeats 800000 in
include hC in
/-- **All rows are replaced.** -/
theorem body_near (h1 : ∀ i, s i < 1) (hN : 0 < N) (t : Sharp S.h) (E : Finset (Fin M)) (e : Mat r) (b : Fin 3) {g : ℕ → ℝ} {C₁ : ℝ} (hg : ∀ d, |g d| ≤ C₁) :
    |S.av E 3 (fun ω z => g (S.c.dist (z 0).1 (z 1).1) * S.body E e ω (z 0) (z 1) (z b)) -
      N * S.av E 3 fun _ z => g (S.c.dist (z 0).1 (z 1).1) * (S.tug E C (S.c.dist (z 0).1 (z b).1) * veer e (fr (z 0).2) (fr (z 1).2) (fr (z b).2)).trace| ≤
      E.card * (Fintype.card r * (Fintype.card r * (t.toll * (C₁ * (2 * ‖e‖) * S.dev E C)))) + C₁ * (S.wave * (2 * ‖e‖)) := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have C0 : 0 ≤ C₁ := (abs_nonneg _).trans (hg 0)
  have L0 := S.h.L0
  have e0 := norm_nonneg e
  obtain ⟨Q, hQ, av⟩ := S.joint E 3
  let V : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) → Mat r := fun p => veer e (fr (p.2 0).2) (fr (p.2 1).2) (fr (p.2 b).2)
  let g' : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) → ℝ := fun p => g (S.c.dist (p.2 0).1 (p.2 1).1)
  have mV (α β : r) : Measurable fun p => V p α β := S.veer_meas e b α β
  have bV (p) (α β : r) : |V p α β| ≤ 2 * ‖e‖ := (entry_le _ α β).trans (veer_norm e _ _ _)
  have mg : Measurable g' := S.dist_meas g 1
  have bg (p) : |g' p| ≤ C₁ := hg _
  have mt : Measurable fun p => (trail S.P.A (S.c.dist (p.2 0).1 (p.2 b).1) * V p).trace := by
    simp only [trace, diag_apply, mul_apply]
    exact Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => (S.dist_meas (fun d => trail S.P.A d α β) b).mul (mV β α)
  have mh (α β : r) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => S.hat C (S.c.dist (p.2 0).1 (p.2 b).1) α β := S.dist_meas (fun d => S.hat C d α β) b
  have mi (i : Fin M) (α : r) (b : Fin 3) : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => S.h.f1 α (p.1.1.1 i) (S.input i p.1 (p.2 b)) := S.slope_meas E i α b
  let rp : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) → ℝ := fun p => S.ripple (S.c.dist (p.2 0).1 (p.2 b).1) ((fr (p.2 0).2)ᵀ * fr (p.2 b).2) (V p)
  have mr : Measurable rp := S.ripple_meas e b
  have br (p) : |rp p| ≤ S.wave * (2 * ‖e‖) :=
    (S.ripple_le h1 _ (overlap_norm (fr_unit _) (fr_unit _)) _).trans (mul_le_mul_of_nonneg_left (veer_norm e _ _ _) S.wave_nonneg)
  -- bounded functions are integrable
  have bd {Φ : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) → ℝ} (m : Measurable Φ) {K : ℝ} (hK : ∀ p, |Φ p| ≤ K) : Integrable Φ Q :=
    Integrable.of_bound m.aestronglyMeasurable K (Eventually.of_forall hK)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, ∀ p, |(trail S.P.A (S.c.dist (p.2 0).1 (p.2 b).1) * V p).trace| ≤ T := by
    have fin : ∃ T : ℝ, ∀ d ≤ k, ‖trail S.P.A d‖ ≤ T := by
      refine ⟨∑ d ∈ Finset.range (k + 1), ‖trail S.P.A d‖, fun d hd => ?_⟩
      exact Finset.single_le_sum (f := fun d => ‖trail S.P.A d‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (by omega))
    obtain ⟨T, hT⟩ := fin
    refine ⟨Fintype.card r * (T * (2 * ‖e‖)), fun p => (trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _))⟩
    have q := hT _ (Stir.top_le S.c (p.2 0).1 (p.2 b).1)
    exact mul_le_mul q (veer_norm e _ _ _) (norm_nonneg _) ((norm_nonneg _).trans q)
  let f : Fin M → r → r → (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) → ℝ := fun i α β p => g' p * V p α β * (S.h.f1 α (p.1.1.1 i) (S.input i p.1 (p.2 0)) * S.h.f1 β (p.1.1.1 i) (S.input i p.1 (p.2 b)))
  let f' : r → r → (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) → ℝ := fun α β p => g' p * V p α β * S.hat C (S.c.dist (p.2 0).1 (p.2 b).1) α β
  let w : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) → ℝ := fun p => g' p * (Real.cos S.θ ^ 2 * (N * (trail S.P.A (S.c.dist (p.2 0).1 (p.2 b).1) * V p).trace))
  have mf (i α β) : Measurable (f i α β) := (mg.mul (mV α β)).mul ((mi i α 0).mul (mi i β b))
  have mf' (α β) : Measurable (f' α β) := (mg.mul (mV α β)).mul (mh α β)
  have mw : Measurable w := mg.mul ((mt.const_mul _).const_mul _)
  have bf (i α β p) : |f i α β p| ≤ C₁ * (2 * ‖e‖) * (S.h.L * S.h.L) := by
    simp only [f, abs_mul]
    refine mul_le_mul (mul_le_mul (bg p) (bV p α β) (abs_nonneg _) C0) (mul_le_mul (S.h.f1_le _ _ _) (S.h.f1_le _ _ _) (abs_nonneg _) L0) (by positivity) (by positivity)
  have bf' (α β p) : |f' α β p| ≤ C₁ * (2 * ‖e‖) * (S.h.L * S.h.L) := by
    simp only [f', abs_mul]
    exact mul_le_mul (mul_le_mul (bg p) (bV p α β) (abs_nonneg _) C0) (S.hat_le C _ α β) (abs_nonneg _) (by positivity)
  have T0 : 0 ≤ T := by
    obtain ⟨p⟩ := Q.nonempty_of_neZero
    exact (abs_nonneg _).trans (hT p)
  have cb : Real.cos S.θ ^ 2 ≤ 1 := Real.cos_sq_le_one _
  have sb : Real.sin S.θ ^ 2 ≤ 1 := Real.sin_sq_le_one _
  have bw (p) : |w p| ≤ C₁ * (N * T) := by
    simp only [w]
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (Real.cos S.θ)), abs_of_pos N0]
    refine mul_le_mul (bg p) ?_ (by positivity) C0
    exact (mul_le_mul cb (mul_le_mul_of_nonneg_left (hT p) N0.le) (by positivity) zero_le_one).trans (one_mul _).le
  have If (i α β) := bd (mf i α β) (bf i α β)
  have If' (α β) := bd (mf' α β) (bf' α β)
  have Iw := bd mw bw
  have Ir : Integrable (fun p => g' p * rp p) Q := bd (mg.mul mr) (K := C₁ * (S.wave * (2 * ‖e‖))) fun p => by rw [abs_mul]; exact mul_le_mul (bg p) (br p) (abs_nonneg _) C0
  have e1 : (fun p => g' p * S.body E e p.1 (p.2 0) (p.2 1) (p.2 b)) = fun p => Real.sin S.θ ^ 2 * ∑ i ∈ E, ∑ α, ∑ β, f i α β p + (w p + g' p * rp p) := by
    funext p
    rw [body, mul_add, mul_add]
    congr 1
    simp only [f, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring
  have e2 : (fun p => N * (g' p * (S.tug E C (S.c.dist (p.2 0).1 (p.2 b).1) * V p).trace)) = fun p => Real.sin S.θ ^ 2 * ∑ _i ∈ E, ∑ α, ∑ β, f' α β p + w p := by
    funext p
    have tr : ((S.hat C (S.c.dist (p.2 0).1 (p.2 b).1))ᵀ * V p).trace = ∑ α, ∑ β, V p α β * S.hat C (S.c.dist (p.2 0).1 (p.2 b).1) α β := by
      simp only [trace, diag_apply, mul_apply, transpose_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _
    rw [tug, Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, tr, Finset.sum_const, nsmul_eq_mul]
    have f2 : ∑ α, ∑ β, f' α β p = g' p * ∑ α, ∑ β, V p α β * S.hat C (S.c.dist (p.2 0).1 (p.2 b).1) α β := by
      simp only [f', Finset.mul_sum, mul_assoc]
    rw [f2]
    simp only [w, smul_eq_mul]
    field_simp
  have mb1 : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => g' p * S.body E e p.1 (p.2 0) (p.2 1) (p.2 b) := by
    rw [e1]
    exact ((Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => mf i α β).const_mul _).add (mw.add (mg.mul mr))
  have bnd3 {f : r → r → ℝ} {K : ℝ} (h : ∀ α β, |f α β| ≤ K) : |∑ α, ∑ β, f α β| ≤ Fintype.card r * (Fintype.card r * K) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun α _ => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β _ => h α β)).trans (le_of_eq ?_))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have bnd4 {f : Fin M → r → r → ℝ} {K : ℝ} (h : ∀ i ∈ E, ∀ α β, |f i α β| ≤ K) : |∑ i ∈ E, ∑ α, ∑ β, f i α β| ≤ E.card * (Fintype.card r * (Fintype.card r * K)) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i hi => bnd3 (h i hi)).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul]
  have a1 : S.av E 3 (fun ω z => g (S.c.dist (z 0).1 (z 1).1) * S.body E e ω (z 0) (z 1) (z b)) = ∫ p, (Real.sin S.θ ^ 2 * ∑ i ∈ E, ∑ α, ∑ β, f i α β p + (w p + g' p * rp p)) ∂Q := by
    rw [av (fun ω z => g (S.c.dist (z 0).1 (z 1).1) * S.body E e ω (z 0) (z 1) (z b)) mb1 ⟨E.card * (Fintype.card r * (Fintype.card r * (C₁ * (2 * ‖e‖) * (S.h.L * S.h.L)))) + (C₁ * (N * T) + C₁ * (S.wave * (2 * ‖e‖))), fun ω z => ?_⟩]
    · exact congrArg (fun f => ∫ p, f p ∂Q) e1
    · have h := congrFun e1 (ω, z)
      change |g' (ω, z) * S.body E e ω (z 0) (z 1) (z b)| ≤ _
      refine (le_of_eq (congrArg abs h)).trans ((abs_add_le _ _).trans (add_le_add ?_ ((abs_add_le _ _).trans (add_le_add (bw _) ?_))))
      · rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul sb (bnd4 fun i _ α β => bf i α β _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
      · rw [abs_mul]; exact mul_le_mul (bg _) (br _) (abs_nonneg _) C0
  have mb2 : Measurable fun p : (((Fin M → Y) × (S.Marks → ℝ)) × S.c.A) × (Fin 3 → S.c.J × St N r) => N * (g' p * (S.tug E C (S.c.dist (p.2 0).1 (p.2 b).1) * V p).trace) := by
    rw [e2]
    exact ((Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun α _ => Finset.measurable_fun_sum _ fun β _ => mf' α β).const_mul _).add mw
  have a2 : N * S.av E 3 (fun _ z => g (S.c.dist (z 0).1 (z 1).1) * (S.tug E C (S.c.dist (z 0).1 (z b).1) * veer e (fr (z 0).2) (fr (z 1).2) (fr (z b).2)).trace) =
      ∫ p, (Real.sin S.θ ^ 2 * ∑ _i ∈ E, ∑ α, ∑ β, f' α β p + w p) ∂Q := by
    have x : N * S.av E 3 (fun _ z => g (S.c.dist (z 0).1 (z 1).1) * (S.tug E C (S.c.dist (z 0).1 (z b).1) * veer e (fr (z 0).2) (fr (z 1).2) (fr (z b).2)).trace) =
        S.av E 3 (fun _ z => N * (g (S.c.dist (z 0).1 (z 1).1) * (S.tug E C (S.c.dist (z 0).1 (z b).1) * veer e (fr (z 0).2) (fr (z 1).2) (fr (z b).2)).trace)) := by
      simp only [Scene.av, draws, integral_const_mul]
    rw [x, av (fun _ z => N * (g (S.c.dist (z 0).1 (z 1).1) * (S.tug E C (S.c.dist (z 0).1 (z b).1) * veer e (fr (z 0).2) (fr (z 1).2) (fr (z b).2)).trace)) mb2 ⟨E.card * (Fintype.card r * (Fintype.card r * (C₁ * (2 * ‖e‖) * (S.h.L * S.h.L)))) + C₁ * (N * T), fun ω z => ?_⟩]
    · exact congrArg (fun f => ∫ p, f p ∂Q) e2
    · have h := congrFun e2 (ω, z)
      refine (le_of_eq (congrArg abs h)).trans ((abs_add_le _ _).trans (add_le_add ?_ (bw _)))
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_mul sb (bnd4 (f := fun _ α β => f' α β (ω, z)) fun i _ α β => bf' α β _) (abs_nonneg _) zero_le_one).trans (one_mul _).le
  have one (i) (hi : i ∈ E) (α β : r) : |∫ p, f i α β p ∂Q - ∫ p, f' α β p ∂Q| ≤ t.toll * (C₁ * (2 * ‖e‖) * S.dev E C) := by
    have mF : Measurable fun q : Fin 3 → St N r => veer e (fr (q 0)) (fr (q 1)) (fr (q b)) α β := veer_three e b α β
    have h := S.row_entry hC t hi α β b hg mF (C₂ := 2 * ‖e‖) fun q => (entry_le _ α β).trans (veer_norm e _ _ _)
    rw [av (fun ω z => f i α β (ω, z)) (mf i α β) ⟨_, fun ω z => bf i α β (ω, z)⟩, av (fun ω z => f' α β (ω, z)) (mf' α β) ⟨_, fun ω z => bf' α β (ω, z)⟩] at h
    exact h
  rw [a1, a2]
  exact swap_rows E If If' Iw Ir (sq_nonneg _) sb one fun p => by rw [abs_mul]; exact mul_le_mul (bg p) (br p) (abs_nonneg _) C0
end Scene
end Projection.Gibbs
#print axioms Projection.Gibbs.Scene.row_entry
#print axioms Projection.Gibbs.Scene.body_near
