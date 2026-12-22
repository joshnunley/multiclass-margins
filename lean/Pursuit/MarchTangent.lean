import Pursuit.MarchTrace
/-! **The tangent equation in the limit.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation

theorem toll_eq {Y : Type} [MeasurableSpace Y] {κ : Type} [Fintype κ] {h h' : Pot Y κ} (e : h' = h) (t : Sharp h) : ∃ t' : Sharp h', t'.toll = t.toll := by
  subst e; exact ⟨t, rfl⟩

namespace Settled
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y]
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
variable {T : March r X Y} {μ : ProbabilityMeasure (Sheet (Block r))} {q p : ℝ → Mat r} {C : ∀ n, Fin (T.k n + 1) → Mat r} (Z : Settled T μ q p C)
variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- The overlaps in the tangent identity. -/
def twist (e : Mat r) (y : Fin 3 × Fin 3 → Mat r) : Mat r := eᵀ * (y (1, 2) - (y (0, 1))ᵀ * y (0, 2))

/-- The same for two equal replicas. -/
def twine (e : Mat r) (y : Fin 3 × Fin 3 → Mat r) : Mat r := eᵀ * (1 - (y (0, 1))ᵀ * y (0, 1))

include Z in
/-- The finite identity, divided by the dimension, with an error that vanishes. -/
theorem balance (t : Sharp T.h) (inv : ∀ n, Rotation.Invariant ((T.S n).ρ.map fr)) (e : Mat r) (g : ℝ →ᵇ ℝ) :
    Tendsto (fun n => (T.S n).av (T.E n) 2 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * ((1 : Mat r) * (T.lap n z (0, 1) * e)).trace) -
      ((T.S n).av (T.E n) 3 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * ((T.S n).tug (T.E n) (C n) (T.gen n z 0 1) * twine e (T.lap n z)).trace) -
        2 * (T.S n).av (T.E n) 3 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * ((T.S n).tug (T.E n) (C n) (T.gen n z 0 2) * twist e (T.lap n z)).trace))) atTop (𝓝 0) := by
  classical
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  set a0 : ℕ → ℝ := fun n => (T.S n).av (T.E n) 2 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * ((1 : Mat r) * (T.lap n z (0, 1) * e)).trace) with ha0
  set a1 : ℕ → ℝ := fun n => (T.S n).av (T.E n) 3 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * ((T.S n).tug (T.E n) (C n) (T.gen n z 0 1) * twine e (T.lap n z)).trace) with ha1
  set a2 : ℕ → ℝ := fun n => (T.S n).av (T.E n) 3 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * ((T.S n).tug (T.E n) (C n) (T.gen n z 0 2) * twist e (T.lap n z)).trace) with ha2
  have gb (n : ℕ) (d : ℕ) : |g (code (T.s n) d)| ≤ ‖g‖ := g.norm_coe_le_norm _
  let err : ℕ → ℝ := fun n => 3 * ((T.E n).card / T.D n * (Fintype.card r * (Fintype.card r * (t.toll * (‖g‖ * (2 * ‖e‖) * (T.S n).dev (T.E n) (C n))))) + ‖g‖ * ((T.S n).wave / T.D n * (2 * ‖e‖)))
  have err0 : Tendsto err atTop (𝓝 0) := by
    have := ((T.rate.mul (((((Z.dev.const_mul (‖g‖ * (2 * ‖e‖))).const_mul t.toll).const_mul (Fintype.card r : ℝ)).const_mul (Fintype.card r : ℝ)))).add ((T.calm.mul_const (2 * ‖e‖)).const_mul ‖g‖)).const_mul 3
    simpa using this
  -- the finite identity
  have key (n : ℕ) : |((T.D n : ℝ) - Fintype.card r) / T.D n * a0 n - (a1 n - 2 * a2 n)| ≤ err n := by
    have N0 : (0:ℝ) < T.D n := Nat.cast_pos.mpr (T.D_pos n)
    obtain ⟨t', ht'⟩ := toll_eq (T.pot n) t
    have tan := (T.S n).tangent (inv n) (T.E n) e (G := fun j j' => g (code (T.s n) ((T.S n).c.dist j j'))) fun j j' => gb n _
    have n1 := (T.S n).body_near (Z.full n) (T.h1 n) (T.D_pos n) t' (T.E n) e 1 (g := fun d => g (code (T.s n) d)) (gb n)
    have n2 := (T.S n).body_near (Z.full n) (T.h1 n) (T.D_pos n) t' (T.E n) e 2 (g := fun d => g (code (T.s n) d)) (gb n)
    have o1 := (T.S n).body_ok (T.h1 n) (T.E n) e 1 (g := fun d => g (code (T.s n) d)) (gb n)
    have o2 := (T.S n).body_ok (T.h1 n) (T.E n) e 2 (g := fun d => g (code (T.s n) d)) (gb n)
    rw [ht'] at n1 n2
    have l0 : (T.S n).av (T.E n) 2 (fun _ z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * ((fr (z 0).2)ᵀ * (fr (z 1).2 * e)).trace) = a0 n := by
      simp only [ha0]
      congr 1; funext _ z
      rw [Matrix.one_mul, March.lap, Matrix.mul_assoc]
    have l1 : (T.S n).av (T.E n) 3 (fun _ z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * ((T.S n).tug (T.E n) (C n) ((T.S n).c.dist (z 0).1 (z 1).1) * veer e (fr (z 0).2) (fr (z 1).2) (fr (z 1).2)).trace) = a1 n := by
      simp only [ha1]
      congr 1; funext _ z
      rw [twine, March.lap, veer, fr_unit, transpose_mul, transpose_transpose]
    have l2 : (T.S n).av (T.E n) 3 (fun _ z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * ((T.S n).tug (T.E n) (C n) ((T.S n).c.dist (z 0).1 (z 2).1) * veer e (fr (z 0).2) (fr (z 1).2) (fr (z 2).2)).trace) = a2 n := by
      simp only [ha2]
      congr 1; funext _ z
      rw [twist, veer]
      simp only [March.lap]
      rw [transpose_mul, transpose_transpose]
    rw [l1] at n1
    rw [l2] at n2
    rw [l0] at tan
    -- the right side splits
    have sp := (T.S n).av_sum (T.E n) 3 (Finset.univ : Finset (Fin 2)) ![1, -2] (Φ := ![fun ω z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * (T.S n).body (T.E n) e ω (z 0) (z 1) (z 1),
      fun ω z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * (T.S n).body (T.E n) e ω (z 0) (z 1) (z 2)]) fun a => by
        fin_cases a
        · exact o1
        · exact o2
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one] at sp
    have re : (T.S n).av (T.E n) 3 (fun ω z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * ((T.S n).body (T.E n) e ω (z 0) (z 1) (z 1) - 2 * (T.S n).body (T.E n) e ω (z 0) (z 1) (z 2))) =
        1 * (T.S n).av (T.E n) 3 (fun ω z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * (T.S n).body (T.E n) e ω (z 0) (z 1) (z 1)) +
          -2 * (T.S n).av (T.E n) 3 (fun ω z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * (T.S n).body (T.E n) e ω (z 0) (z 1) (z 2)) := by
      rw [← sp]
      congr 1; funext ω z; ring
    rw [re] at tan
    set b1 := (T.S n).av (T.E n) 3 (fun ω z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * (T.S n).body (T.E n) e ω (z 0) (z 1) (z 1))
    set b2 := (T.S n).av (T.E n) 3 (fun ω z => g (code (T.s n) ((T.S n).c.dist (z 0).1 (z 1).1)) * (T.S n).body (T.E n) e ω (z 0) (z 1) (z 2))
    set B : ℝ := (T.E n).card * (Fintype.card r * (Fintype.card r * (t.toll * (‖g‖ * (2 * ‖e‖) * (T.S n).dev (T.E n) (C n))))) + ‖g‖ * ((T.S n).wave * (2 * ‖e‖)) with hB
    have eq : ((T.D n : ℝ) - Fintype.card r) / T.D n * a0 n - (a1 n - 2 * a2 n) = ((b1 - T.D n * a1 n) - 2 * (b2 - T.D n * a2 n)) / T.D n := by
      rw [div_mul_eq_mul_div, tan]; field_simp; ring
    have eb : err n = 3 * B / T.D n := by simp only [err, hB]; field_simp
    rw [eq, eb, abs_div, abs_of_pos N0]
    refine div_le_div_of_nonneg_right ?_ N0.le
    rw [abs_le] at n1 n2 ⊢
    constructor <;> linarith [n1.1, n1.2, n2.1, n2.2]
  -- the factor in front tends to one
  have b0 (n : ℕ) : |a0 n| ≤ ‖g‖ * (Fintype.card r * ‖e‖) := by
    obtain ⟨Q, hQ, j⟩ := (T.S n).joint (T.E n) 2
    have ok := T.term_ok n (m := 2) (F := fun y => ((1 : Mat r) * (y (0, 1) * e)).trace)
      ((continuous_const.matrix_mul ((continuous_apply (0, 1)).matrix_mul continuous_const)).matrix_trace) g (i₀ := 0) (j₀ := 1) (i := 0) (j := 1) (by decide) (by decide) (u := fun _ => 1) (C := 1) fun _ _ => abs_one.le
    have e1 : a0 n = ∫ p, g (code (T.s n) (T.gen n p.2 0 1)) * ((1 : Mat r) * (T.lap n p.2 (0, 1) * e)).trace * 1 ∂Q := by
      rw [← j _ ok.1 ok.2]; simp only [mul_one, ha0]
    rw [e1]
    have := norm_integral_le_of_norm_le_const (μ := Q) (f := fun p => g (code (T.s n) (T.gen n p.2 0 1)) * ((1 : Mat r) * (T.lap n p.2 (0, 1) * e)).trace * 1) (C := ‖g‖ * (Fintype.card r * ‖e‖)) (Eventually.of_forall fun p => by
      rw [mul_one, Matrix.one_mul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (g.norm_coe_le_norm _) ((trace_le _).trans (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans ?_) (Nat.cast_nonneg _))) (abs_nonneg _) (norm_nonneg _)
      exact (mul_le_mul_of_nonneg_right (T.lap_norm n p.2 (0, 1)) (norm_nonneg _)).trans (one_mul _).le)
    rwa [probReal_univ, mul_one] at this
  have inv0 : Tendsto (fun n => (Fintype.card r : ℝ) / T.D n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp T.grow)
  have small : Tendsto (fun n => (Fintype.card r : ℝ) / T.D n * a0 n) atTop (𝓝 0) := by
    refine squeeze_zero_norm (a := fun n => (Fintype.card r : ℝ) / T.D n * (‖g‖ * (Fintype.card r * ‖e‖))) (fun n => ?_) (by simpa using inv0.mul_const (‖g‖ * (Fintype.card r * ‖e‖)))
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (Fintype.card r : ℝ) / T.D n)]
    exact mul_le_mul_of_nonneg_left (b0 n) (by positivity)
  have main : Tendsto (fun n => ((T.D n : ℝ) - Fintype.card r) / T.D n * a0 n - (a1 n - 2 * a2 n)) atTop (𝓝 0) := squeeze_zero_norm key err0
  have s := main.add small
  rw [add_zero] at s
  refine s.congr fun n => ?_
  have N0 : (T.D n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (T.D_pos n)).ne'
  field_simp; ring

include Z in
/-- **The tangent equation of the limit paths.** -/
theorem tested (t : Sharp T.h) (inv : ∀ n, Rotation.Invariant ((T.S n).ρ.map fr)) (hα : 0 ≤ T.α) : Tested (fun x => x) (T.mix p) q := by
  obtain ⟨Pa, Ma, Ra, Na, Ka, La⟩ := Z.mix_ok hα
  have tr := Z.track
  obtain ⟨K, hK⟩ := Z.tug_le
  have q1 (x : ℝ) : ‖q x‖ ≤ 1 := Pressure.Direct.contraction (tr.pos x) (tr.cap x)
  have qs (x : ℝ) : (q x)ᵀ = q x := by simpa using (nonneg_iff_posSemidef.mp (tr.pos x)).isHermitian.eq
  have as (x : ℝ) : (T.mix p x)ᵀ = T.mix p x := by simpa using (nonneg_iff_posSemidef.mp (Na x)).isHermitian.eq
  have d := tr.tri
  have rng (i j : ℕ) (h : i ≠ j) : ∀ᵐ R ∂(μ : Measure (Sheet (Block r))), age i j R ∈ Icc (0:ℝ) 1 := (tr.clock i j h).quasiMeasurePreserving.ae (inside.mono fun _ h => Ico_subset_Icc_self h)
  refine d.tested Pa tr.path score_id fun g => ?_
  set I1 := ∫ R, g (age 0 1 R) • mainTerm (T.mix p) q (age 0 1 R) ∂(μ : Measure (Sheet (Block r))) with hI1
  set I2 := ∫ R, g (age 0 1 R) • Ordered.third (T.mix p) q (age 0 1 R) (age 0 2 R) (age 1 2 R) ∂(μ : Measure (Sheet (Block r))) with hI2
  suffices h : I1 = (2:ℝ) • I2 by
    refine ⟨fun _ => I1, fun _ => I2, ?_, tendsto_const_nhds, tendsto_const_nhds⟩
    simp only [h, sub_self]; exact tendsto_const_nhds
  have i1 : Integrable (fun R : Sheet (Block r) => g (age 0 1 R) • mainTerm (T.mix p) q (age 0 1 R)) (μ : Measure (Sheet (Block r))) := by
    have h := (Pa.main_term tr.path).test_int score_id g
    have c := (tr.clock 0 1 (by decide)).integrable_comp h.aestronglyMeasurable |>.mpr h
    exact c
  have i2 : Integrable (fun R : Sheet (Block r) => g (age 0 1 R) • Ordered.third (T.mix p) q (age 0 1 R) (age 0 2 R) (age 1 2 R)) (μ : Measure (Sheet (Block r))) :=
    (bounded Pa tr.path score_id g (age_meas 0 1) (age_meas 0 2) (age_meas 1 2) (by
      filter_upwards [rng 0 1 (by decide), rng 0 2 (by decide), rng 1 2 (by decide)] with R a b c
      exact ⟨a, b, c⟩)).2
  refine ext_iff_trace_mul_left.mpr fun e => ?_
  let L : Mat r →L[ℝ] ℝ := ((Matrix.traceLinearMap r ℝ ℝ).comp (LinearMap.mulLeft ℝ e)).toContinuousLinearMap
  have L1 : (e * I1).trace = ∫ R, g (age 0 1 R) * (e * mainTerm (T.mix p) q (age 0 1 R)).trace ∂(μ : Measure (Sheet (Block r))) := by
    have := L.integral_comp_comm i1
    refine this.symm.trans (integral_congr_ae (Eventually.of_forall fun R => ?_))
    change (e * (g (age 0 1 R) • mainTerm (T.mix p) q (age 0 1 R))).trace = _
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have L2 : (e * I2).trace = ∫ R, g (age 0 1 R) * (e * Ordered.third (T.mix p) q (age 0 1 R) (age 0 2 R) (age 1 2 R)).trace ∂(μ : Measure (Sheet (Block r))) := by
    have := L.integral_comp_comm i2
    refine this.symm.trans (integral_congr_ae (Eventually.of_forall fun R => ?_))
    change (e * (g (age 0 1 R) • Ordered.third (T.mix p) q (age 0 1 R) (age 0 2 R) (age 1 2 R))).trace = _
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  rw [Matrix.mul_smul, trace_smul, smul_eq_mul, L1, L2]
  -- the three limits
  have tug := Z.tug_tendsto
  have cl (i j : ℕ) (h : i ≠ j) : ∀ᵐ R ∂(μ : Measure (Sheet (Block r))), clip (R i j).1 = q (age i j R) := (tr.edge i j h).mono fun R h => by rw [h, clip_eq (q1 _)]
  have c0 : Continuous fun y : Fin 2 × Fin 2 → Mat r => y (0, 1) * e := (continuous_apply (0, 1)).matrix_mul continuous_const
  have c1 : Continuous (twine (r := r) e) := continuous_const.matrix_mul (continuous_const.sub ((continuous_apply (0, 1)).matrix_transpose.matrix_mul (continuous_apply (0, 1))))
  have c2 : Continuous (twist (r := r) e) := continuous_const.matrix_mul ((continuous_apply (1, 2)).sub ((continuous_apply (0, 1)).matrix_transpose.matrix_mul (continuous_apply (0, 2))))
  have t0 := T.avg_trace tr c0 g (i₀ := 0) (j₀ := 1) (i := 0) (j := 1) (by decide) (by decide) (U := fun _ _ => 1) (V := fun _ => 1) stronglyMeasurable_const (K := ‖(1 : Mat r)‖) (fun _ _ _ => le_rfl) (fun _ => le_rfl) (Eventually.of_forall fun _ => tendsto_const_nhds)
  have K1 (x : ℝ) : ‖T.mix p x‖ ≤ max K Ka := (La x).trans (le_max_right _ _)
  have K2 (n d) (hd : d ≤ T.k n) : ‖(T.S n).tug (T.E n) (C n) d‖ ≤ max K Ka := (hK n d hd).trans (le_max_left _ _)
  have t1 := T.avg_trace tr c1 g (i₀ := 0) (j₀ := 1) (i := 0) (j := 1) (by decide) (by decide) (U := fun n d => (T.S n).tug (T.E n) (C n) d) Pa.meas K2 K1 tug
  have t2 := T.avg_trace tr c2 g (i₀ := 0) (j₀ := 1) (i := 0) (j := 2) (by decide) (by decide) (U := fun n d => (T.S n).tug (T.E n) (C n) d) Pa.meas K2 K1 tug
  have b := tendsto_nhds_unique (Z.balance t inv e g) (t0.sub (t1.sub (t2.const_mul 2)))
  -- the limits as integrals of traces
  have pq : Path fun s => T.mix p s * (1 - q s ^ 2) := by
    simp only [pow_two]
    exact Pa.times ((Path.const 1).minus (tr.path.times tr.path))
  have il (G : ℝ → Mat r) (h : Path G) : Integrable (fun R : Sheet (Block r) => g (age 0 1 R) * (e * G (age 0 1 R)).trace) (μ : Measure (Sheet (Block r))) := by
    have h1 := h.test_int score_id g
    have h2 := L.integrable_comp ((tr.clock 0 1 (by decide)).integrable_comp h1.aestronglyMeasurable |>.mpr h1)
    refine h2.congr (Eventually.of_forall fun R => ?_)
    change (e * (g (age 0 1 R) • G (age 0 1 R))).trace = _
    rw [Matrix.mul_smul, trace_smul, smul_eq_mul]
  have flip (A M : Mat r) (hA : Aᵀ = A) : (A * (eᵀ * M)).trace = (e * (A * Mᵀ)).trace := by
    rw [← trace_transpose, transpose_mul, transpose_mul, transpose_transpose, hA, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc]
  have m0 : ∫ R, g (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) * ((1 : Mat r) * (clip (R ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ)).1 * e)).trace ∂(μ : Measure (Sheet (Block r))) = ∫ R, g (age 0 1 R) * (e * q (age 0 1 R)).trace ∂(μ : Measure (Sheet (Block r))) := by
    refine integral_congr_ae ((cl 0 1 (by decide)).mono fun R h => ?_)
    change g (age 0 1 R) * ((1 : Mat r) * (clip (R 0 1).1 * e)).trace = _
    beta_reduce
    rw [h, Matrix.one_mul, trace_mul_comm]
  have m1 : ∫ R, g (age ((0 : Fin 3) : ℕ) ((1 : Fin 3) : ℕ) R) * (T.mix p (age ((0 : Fin 3) : ℕ) ((1 : Fin 3) : ℕ) R) * twine e fun p : Fin 3 × Fin 3 => clip (R p.1 p.2).1).trace ∂(μ : Measure (Sheet (Block r))) =
      ∫ R, g (age 0 1 R) * (e * (T.mix p (age 0 1 R) * (1 - q (age 0 1 R) ^ 2))).trace ∂(μ : Measure (Sheet (Block r))) := by
    refine integral_congr_ae ((cl 0 1 (by decide)).mono fun R h => ?_)
    change g (age 0 1 R) * (T.mix p (age 0 1 R) * (eᵀ * (1 - (clip (R 0 1).1)ᵀ * clip (R 0 1).1))).trace = _
    beta_reduce
    rw [h, qs, flip _ _ (as _), transpose_sub, transpose_mul, qs, transpose_one, pow_two]
  have m2 : ∫ R, g (age ((0 : Fin 3) : ℕ) ((1 : Fin 3) : ℕ) R) * (T.mix p (age ((0 : Fin 3) : ℕ) ((2 : Fin 3) : ℕ) R) * twist e fun p : Fin 3 × Fin 3 => clip (R p.1 p.2).1).trace ∂(μ : Measure (Sheet (Block r))) =
      ∫ R, g (age 0 1 R) * (e * Ordered.third (T.mix p) q (age 0 1 R) (age 0 2 R) (age 1 2 R)).trace ∂(μ : Measure (Sheet (Block r))) := by
    refine integral_congr_ae ?_
    filter_upwards [cl 0 1 (by decide), cl 0 2 (by decide), cl 1 2 (by decide)] with R h1 h2 h3
    change g (age 0 1 R) * (T.mix p (age 0 2 R) * (eᵀ * (clip (R 1 2).1 - (clip (R 0 1).1)ᵀ * clip (R 0 2).1))).trace = _
    rw [h1, h2, h3, qs, flip _ _ (as _), transpose_sub, transpose_mul, qs, qs, qs, Ordered.third]
  have m3 : ∫ R, g (age 0 1 R) * (e * mainTerm (T.mix p) q (age 0 1 R)).trace ∂(μ : Measure (Sheet (Block r))) =
      ∫ R, g (age 0 1 R) * (e * (T.mix p (age 0 1 R) * (1 - q (age 0 1 R) ^ 2))).trace ∂(μ : Measure (Sheet (Block r))) - ∫ R, g (age 0 1 R) * (e * q (age 0 1 R)).trace ∂(μ : Measure (Sheet (Block r))) := by
    rw [← integral_sub (il _ pq) (il _ tr.path)]
    refine integral_congr_ae (Eventually.of_forall fun R => ?_)
    simp only [mainTerm]
    rw [Matrix.mul_sub, trace_sub]; ring
  rw [m0, m1, m2] at b
  rw [m3]
  linarith
end Settled
end Projection.Gibbs
#print axioms Projection.Gibbs.Settled.balance
#print axioms Projection.Gibbs.Settled.tested
