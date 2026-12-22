import Pursuit.SceneChord
import Pursuit.MarchPair
/-! **The limit of the derivative of the pressure.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Ordered Projection.Observation Projection.Pressure

/-- Traces of the overlaps against a function of the level are bounded and measurable. -/
theorem March.trace_ok {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y] [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
    (T : March r X Y) (n : ℕ) {m : ℕ} {F : (Fin m × Fin m → Mat r) → Mat r} (cF : Continuous F) (g : ℝ →ᵇ ℝ) {i₀ j₀ i j : Fin m} (h₀ : i₀ ≠ j₀) (hij : i ≠ j) {U : ℕ → Mat r} {K : ℝ} (hU : ∀ d ≤ T.k n, ‖U d‖ ≤ K) :
    Measurable (Function.uncurry fun (_ : ((Fin (T.M n) → Y) × ((T.S n).Marks → ℝ)) × (T.S n).c.A) (z : Fin m → (T.S n).c.J × St (T.D n) r) => g (code (T.s n) (T.gen n z i₀ j₀)) * (U (T.gen n z i j) * F (T.lap n z)).trace) ∧
      ∃ K, ∀ (_ : ((Fin (T.M n) → Y) × ((T.S n).Marks → ℝ)) × (T.S n).c.A) (z : Fin m → (T.S n).c.J × St (T.D n) r), |g (code (T.s n) (T.gen n z i₀ j₀)) * (U (T.gen n z i j) * F (T.lap n z)).trace| ≤ K := by
  have cf (p : r × r) : Continuous fun y => F y p.2 p.1 := (continuous_id.matrix_elem p.2 p.1).comp cF
  have ok (p : r × r) := T.term_ok n (cf p) g h₀ hij (u := fun d => U d p.1 p.2) (C := K) fun d hd => (entry_le _ _ _).trans (hU d hd)
  have e (z : Fin m → (T.S n).c.J × St (T.D n) r) : g (code (T.s n) (T.gen n z i₀ j₀)) * (U (T.gen n z i j) * F (T.lap n z)).trace =
      ∑ p : r × r, g (code (T.s n) (T.gen n z i₀ j₀)) * F (T.lap n z) p.2 p.1 * U (T.gen n z i j) p.1 p.2 := by
    rw [trace_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by ring
  choose B hB using fun p => (ok p).2
  simp only [e]
  refine ⟨Finset.measurable_fun_sum _ fun p _ => (ok p).1, ∑ p, B p, fun ω z => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => hB p ω z)⟩

namespace Settled
variable {r : Type} [Fintype r] [DecidableEq r] {X Y : Type} [Fintype X] [MeasurableSpace Y]
variable [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]
variable {T : March r X Y} {μ : ProbabilityMeasure (Sheet (Block r))} {q p : ℝ → Mat r} {C : ∀ n, Fin (T.k n + 1) → Mat r} (Z : Settled T μ q p C)
variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- The average in the derivative, per dimension. -/
def _root_.Projection.Gibbs.March.pull (T : March r X Y) (n : ℕ) : ℝ := (T.S n).av (T.E n) 2 (fun ω z => (T.S n).chord (T.E n) ω (z 0) (z 1)) / T.D n

include Z
theorem transpose_p (x : ℝ) : (p x)ᵀ = p x := by simpa using (nonneg_iff_posSemidef.mp (Z.pos x)).isHermitian.eq

theorem hat_tendsto : ∀ᵐ x ∂uniform, Tendsto (fun n => (((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) (passed (T.s n) x))ᵀ) atTop (𝓝 (T.α • p x)) := by
  filter_upwards [Z.resp] with x h1
  have t1 : Tendsto (fun n => ((T.S n).hat (C n) (passed (T.s n) x))ᵀ) atTop (𝓝 (p x)) := by
    have := (continuous_id.matrix_transpose.tendsto (p x)).comp h1
    simp only [id] at this
    rwa [Z.transpose_p x] at this
  exact T.rate.smul t1

/-- **The limit of the derivative.** -/
theorem pull_tendsto (t : Sharp T.h) (hα : 0 ≤ T.α) : Tendsto T.pull atTop (𝓝 (bil (T.α • p - T.a) (q - T.β) - bil T.a T.β)) := by
  classical
  let _ : MeasurableSpace r := ⊤
  have _ : MeasurableSingletonClass r := ⟨fun _ => trivial⟩
  have tr := Z.track
  have L0 := mul_self_nonneg T.h.L
  -- the rows are replaced
  have near : Tendsto (fun n => T.pull n - (T.S n).av (T.E n) 2 fun _ z => (T.S n).tie (T.E n) (C n) (T.gen n z 0 1) (T.lap n z (0, 1))) atTop (𝓝 0) := by
    have e0 : Tendsto (fun n => ((T.E n).card : ℝ) / T.D n * (Fintype.card r * (Fintype.card r * (t.toll * (2 * (T.S n).dev (T.E n) (C n)))))) atTop (𝓝 0) := by
      simpa using T.rate.mul ((((Z.dev.const_mul 2).const_mul t.toll).const_mul (Fintype.card r : ℝ)).const_mul (Fintype.card r : ℝ))
    refine squeeze_zero_norm (fun n => ?_) e0
    obtain ⟨t', ht'⟩ := toll_eq (T.pot n) t
    have N0 : (0:ℝ) < T.D n := Nat.cast_pos.mpr (T.D_pos n)
    have h := (T.S n).chord_near (Z.full n) (T.D_pos n) t' (T.E n)
    rw [ht'] at h
    have e : T.pull n - (T.S n).av (T.E n) 2 (fun _ z => (T.S n).tie (T.E n) (C n) (T.gen n z 0 1) (T.lap n z (0, 1))) =
        ((T.S n).av (T.E n) 2 (fun ω z => (T.S n).chord (T.E n) ω (z 0) (z 1)) - T.D n * (T.S n).av (T.E n) 2 fun _ z => (T.S n).tie (T.E n) (C n) (T.gen n z 0 1) (T.lap n z (0, 1))) / T.D n := by
      rw [March.pull]; field_simp
    rw [e, Real.norm_eq_abs, abs_div, abs_of_pos N0, div_le_iff₀ N0]
    refine h.trans (le_of_eq ?_)
    field_simp
  -- the limits of the two parts
  obtain ⟨R, hR⟩ := T.rate.bddAbove_range
  have hR' (n : ℕ) : ((T.E n).card : ℝ) / T.D n ≤ R := hR ⟨n, rfl⟩
  have cc (n : ℕ) : (0:ℝ) ≤ ((T.E n).card : ℝ) / T.D n := by positivity
  have R0 : 0 ≤ R := (cc 0).trans (hR' 0)
  set K0 : ℝ := Fintype.card r * (T.h.L * T.h.L) with hK0
  have K00 : 0 ≤ K0 := by positivity
  have hb (n d) : ‖(((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) d)ᵀ‖ ≤ R * K0 := by
    have e : ((T.S n).hat (C n) d)ᵀ = (T.S n).hat (C n) d := (hatOf_props (T.S n).ν (T.h0 n) (T.S n).h (fun α l β => C n l α β) d).1
    rw [e, norm_smul, Real.norm_of_nonneg (cc n)]
    exact mul_le_mul (hR' n) ((T.hat_props n (C n)).2.2 d) (norm_nonneg _) R0
  have pb (x) : ‖T.α • p x‖ ≤ R * K0 := by
    have a : T.α ≤ R := le_of_tendsto' T.rate hR'
    rw [norm_smul, Real.norm_of_nonneg hα]
    exact mul_le_mul a (Z.le x) (norm_nonneg _) R0
  have ab : ∀ᵐ x ∂uniform, Tendsto (fun n => trail (T.S n).P.A (passed (T.s n) x)) atTop (𝓝 (T.a x)) := by
    filter_upwards [path_cont T.a_mono T.a_pos, inside] with x h2 h3
    refine (h2.tendsto.comp (T.near.shrink x h3)).congr fun n => ?_
    rw [T.hA n _ (passed_le _ _)]; rfl
  have bb : ∀ᵐ x ∂uniform, Tendsto (fun n => trail (T.S n).P.B (passed (T.s n) x)) atTop (𝓝 (T.β x)) := by
    filter_upwards [path_cont T.β_mono T.β_pos, inside] with x h2 h3
    refine (h2.tendsto.comp (T.near.shrink x h3)).congr' ?_
    filter_upwards [T.not_top h3] with n hn
    rw [T.hB n _ (passed_le _ _), onto, if_pos hn]; rfl
  have b1 (n d) (hd : d ≤ T.k n) : ‖trail (T.S n).P.B d‖ ≤ 1 := by
    rw [T.hB n d hd, onto]
    split_ifs
    · exact Direct.contraction (T.β_pos _) (T.β_cap _)
    · exact Direct.contraction zero_le_one le_rfl
  have β1 (x) : ‖T.β x‖ ≤ 1 := Direct.contraction (T.β_pos x) (T.β_cap x)
  have c1 : Continuous fun y : Fin 2 × Fin 2 → Mat r => y (0, 1) := continuous_apply (0, 1)
  have c2 : Continuous fun _ : Fin 2 × Fin 2 → Mat r => (1 : Mat r) := continuous_const
  let g : ℝ →ᵇ ℝ := BoundedContinuousFunction.const ℝ 1
  have t1 := T.avg_trace tr c1 g (i₀ := 0) (j₀ := 1) (i := 0) (j := 1) (by decide) (by decide) (U := fun n d => (((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) d)ᵀ - trail (T.S n).P.A d) (V := fun x => T.α • p x - T.a x)
    ((Z.path.meas.const_smul T.α).sub T.a_path.meas) (K := R * K0 + T.K) (fun n d hd => (norm_sub_le _ _).trans (add_le_add (hb n d) (by rw [T.hA n d hd]; exact T.a_le _)))
    (fun x => (norm_sub_le _ _).trans (add_le_add (pb x) (T.a_le x))) (by filter_upwards [Z.hat_tendsto, ab] with x h1 h2 using h1.sub h2)
  have t2 := T.avg_trace tr c2 g (i₀ := 0) (j₀ := 1) (i := 0) (j := 1) (by decide) (by decide) (U := fun n d => ((((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) d)ᵀ) * trail (T.S n).P.B d) (V := fun x => (T.α • p x) * T.β x)
    ((Z.path.meas.const_smul T.α).mul T.β_path.meas) (K := R * K0 * 1) (fun n d hd => (norm_mul_le _ _).trans (mul_le_mul (hb n d) (b1 n d hd) (norm_nonneg _) (by positivity)))
    (fun x => (norm_mul_le _ _).trans (mul_le_mul (pb x) (β1 x) (norm_nonneg _) (by positivity))) (by filter_upwards [Z.hat_tendsto, bb] with x h1 h2 using h1.mul h2)
  have cl : ∀ᵐ R ∂(μ : Measure (Sheet (Block r))), clip (R 0 1).1 = q (age 0 1 R) := (tr.edge 0 1 (by decide)).mono fun R h => by rw [h, clip_eq (Direct.contraction (tr.pos _) (tr.cap _))]
  have ck := tr.clock 0 1 (by decide)
  have Pp : Path (T.α • p) := ⟨Z.path.meas.const_smul _, R * K0, by positivity, fun x _ => pb x⟩
  have move {G : ℝ → Mat r} (hG : Path G) : ∫ R, (G (age 0 1 R)).trace ∂(μ : Measure (Sheet (Block r))) = ∫ x, (G x).trace ∂uniform := by
    have m : StronglyMeasurable fun x => (G x).trace := (continuous_id.matrix_trace).comp_stronglyMeasurable hG.meas
    have e := integral_map (μ := (μ : Measure (Sheet (Block r)))) ck.measurable.aemeasurable m.aestronglyMeasurable
    rw [ck.map_eq] at e
    exact e.symm
  have P1 : Path fun x => (T.α • p x - T.a x) * q x := (Pp.minus T.a_path).times tr.path
  have P2 : Path fun x => (T.α • p x) * T.β x := Pp.times T.β_path
  have l1 : ∫ R, g (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) * ((T.α • p (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) - T.a (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R)) * clip (R ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ)).1).trace ∂(μ : Measure (Sheet (Block r))) =
      ∫ x, ((T.α • p x - T.a x) * q x).trace ∂uniform := by
    rw [← move P1]
    refine integral_congr_ae (cl.mono fun R h => ?_)
    change 1 * ((T.α • p (age 0 1 R) - T.a (age 0 1 R)) * clip (R 0 1).1).trace = _
    rw [h, one_mul]
  have l2 : ∫ R, g (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) * ((T.α • p (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R)) * T.β (age ((0 : Fin 2) : ℕ) ((1 : Fin 2) : ℕ) R) * 1).trace ∂(μ : Measure (Sheet (Block r))) =
      ∫ x, ((T.α • p x) * T.β x).trace ∂uniform := by
    rw [← move P2]
    refine integral_congr_ae (Eventually.of_forall fun R => ?_)
    change 1 * ((T.α • p (age 0 1 R)) * T.β (age 0 1 R) * 1).trace = _
    rw [Matrix.mul_one, one_mul]
  have as (x : ℝ) : (T.a x)ᵀ = T.a x := by simpa using (nonneg_iff_posSemidef.mp (T.a_pos x)).isHermitian.eq
  have trI {G : ℝ → Mat r} (hG : Path G) : Integrable (fun x => (G x).trace) uniform := (Matrix.traceLinearMap r ℝ ℝ).toContinuousLinearMap.integrable_comp hG.int
  have P3 : Path fun x => (T.α • p x - T.a x) * (q x - T.β x) := (Pp.minus T.a_path).times (tr.path.minus T.β_path)
  have val : bil (T.α • p - T.a) (q - T.β) - bil T.a T.β = ∫ x, ((T.α • p x - T.a x) * q x).trace ∂uniform - ∫ x, ((T.α • p x) * T.β x).trace ∂uniform := by
    have b1 : bil (T.α • p - T.a) (q - T.β) = ∫ x, ((T.α • p x - T.a x) * (q x - T.β x)).trace ∂uniform := by
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      change ((T.α • p x - T.a x)ᵀ * (q x - T.β x)).trace = _
      rw [transpose_sub, transpose_smul, Z.transpose_p, as]
    have b2 : bil T.a T.β = ∫ x, (T.a x * T.β x).trace ∂uniform := integral_congr_ae (Eventually.of_forall fun x => by simp only [as])
    rw [b1, b2, ← integral_sub (trI P3) (trI (T.a_path.times T.β_path)), ← integral_sub (trI P1) (trI P2)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [← trace_sub]
    congr 1
    noncomm_ring
  have tie_eq (n : ℕ) : (T.S n).av (T.E n) 2 (fun _ z => (T.S n).tie (T.E n) (C n) (T.gen n z 0 1) (T.lap n z (0, 1))) =
      (T.S n).av (T.E n) 2 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * (((((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) (T.gen n z 0 1))ᵀ - trail (T.S n).P.A (T.gen n z 0 1)) * T.lap n z (0, 1)).trace) -
      (T.S n).av (T.E n) 2 (fun _ z => g (code (T.s n) (T.gen n z 0 1)) * (((((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) (T.gen n z 0 1))ᵀ) * trail (T.S n).P.B (T.gen n z 0 1) * 1).trace) := by
    have o1 := T.trace_ok n c1 g (i₀ := 0) (j₀ := 1) (i := 0) (j := 1) (by decide) (by decide) (U := fun d => (((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) d)ᵀ - trail (T.S n).P.A d) (K := R * K0 + T.K)
      fun d hd => (norm_sub_le _ _).trans (add_le_add (hb n d) (by rw [T.hA n d hd]; exact T.a_le _))
    have o2 := T.trace_ok n c2 g (i₀ := 0) (j₀ := 1) (i := 0) (j := 1) (by decide) (by decide) (U := fun d => ((((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) d)ᵀ) * trail (T.S n).P.B d) (K := R * K0 * 1)
      fun d hd => (norm_mul_le _ _).trans (mul_le_mul (hb n d) (b1 n d hd) (norm_nonneg _) (by positivity))
    have sp := (T.S n).av_sum (T.E n) 2 (Finset.univ : Finset (Fin 2)) ![1, -1] (Φ := ![fun _ z => g (code (T.s n) (T.gen n z 0 1)) * (((((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) (T.gen n z 0 1))ᵀ - trail (T.S n).P.A (T.gen n z 0 1)) * T.lap n z (0, 1)).trace,
      fun _ z => g (code (T.s n) (T.gen n z 0 1)) * (((((T.E n).card : ℝ) / T.D n) • ((T.S n).hat (C n) (T.gen n z 0 1))ᵀ) * trail (T.S n).P.B (T.gen n z 0 1) * 1).trace]) fun a => by
        fin_cases a
        · exact o1
        · exact o2
    simp only [Fin.sum_univ_two, cons_val_zero, cons_val_one] at sp
    rw [one_mul, neg_one_mul, ← sub_eq_add_neg] at sp
    rw [← sp]
    congr 1
    funext _ z
    change _ = 1 * (1 * _) + -1 * (1 * _)
    rw [Scene.tie, Matrix.mul_one, one_mul, one_mul, neg_one_mul, one_mul, ← sub_eq_add_neg, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, trace_sub, trace_smul, trace_smul, Matrix.mul_sub, trace_sub, smul_eq_mul, smul_eq_mul]
    ring
  rw [val, ← l1, ← l2]
  have fin := near.add (t1.sub t2)
  rw [zero_add] at fin
  refine fin.congr fun n => ?_
  rw [tie_eq n]
  exact sub_add_cancel _ _

/-- **The derivative has the right sign in the limit.** -/
theorem pull_limit (t : Sharp T.h) (inv : ∀ n, Rotation.Invariant ((T.S n).ρ.map fr)) (hα : 0 ≤ T.α) (hθ : 0 < Real.sin T.θ ^ 2) {L : Mat r} (y : Direct.Pair T.a T.β L) :
    ∃ v, Tendsto T.pull atTop (𝓝 v) ∧ -bil T.a T.β ≤ v :=
  ⟨_, Z.pull_tendsto t hα, by linarith [Z.sign t inv hα hθ y]⟩
end Settled
end Projection.Gibbs
#print axioms Projection.Gibbs.Settled.pull_tendsto
#print axioms Projection.Gibbs.Settled.pull_limit
