import Pursuit.QuadLow
import Pursuit.HoistForm
import Pursuit.Averages
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
/-! **A Gaussian integral over a cube.** The log integral of the exponential of a quadratic function
over a large cube is close to that over the whole space. The error is small in the size of the cube,
times a sum of exponentials of the coordinates of the maximizer. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r]

/-- The cube. -/
def cube (r : Type) (R : ℝ) : Set (r → ℝ) := {z | ∀ α, |z α| ≤ R}

theorem cube_meas (R : ℝ) : MeasurableSet (cube r R) := by
  have : cube r R = ⋂ α, {z | |z α| ≤ R} := by ext z; simp [cube]
  rw [this]
  exact MeasurableSet.iInter fun α => measurableSet_le (measurable_pi_apply α).abs measurable_const

/-- **The Gaussian integral** in one row. -/
theorem gauss_one {K : Mat r} (hK : K.PosDef) (p : r → ℝ) : Integrable (fun z => Real.exp ((z ⬝ᵥ z - z ⬝ᵥ (K *ᵥ z)) / 2 + z ⬝ᵥ p)) (gauss r) ∧
    ∫ z, Real.exp ((z ⬝ᵥ z - z ⬝ᵥ (K *ᵥ z)) / 2 + z ⬝ᵥ p) ∂gauss r = Real.exp (p ⬝ᵥ (K⁻¹ *ᵥ p) / 2 - Real.log K.det / 2) := by
  have q := gauss_quad (n := Unit) hK fun x => p x.2
  have m : MeasurePreserving (fun y : Unit × r → ℝ => fun β => y ((), β)) (gauss (Unit × r)) (gauss r) := draw_sub (μ := gaussianReal 0 1) fun a b e => by simpa using e
  have c : Continuous fun z : r → ℝ => Real.exp ((z ⬝ᵥ z - z ⬝ᵥ (K *ᵥ z)) / 2 + z ⬝ᵥ p) :=
    ((((continuous_id.dotProduct continuous_id).sub (continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id))).div_const 2).add (continuous_id.dotProduct continuous_const)).rexp
  have l : ∫⁻ z, ENNReal.ofReal (Real.exp ((z ⬝ᵥ z - z ⬝ᵥ (K *ᵥ z)) / 2 + z ⬝ᵥ p)) ∂gauss r = ENNReal.ofReal (Real.exp (p ⬝ᵥ (K⁻¹ *ᵥ p) / 2 - Real.log K.det / 2)) := by
    rw [← m.lintegral_comp c.measurable.ennreal_ofReal]
    simp only [Finset.univ_unique, Finset.sum_singleton, Fintype.card_unique, pow_one] at q
    refine q.trans ?_
    congr 1
    rw [Real.exp_sub, div_eq_mul_inv, mul_comm]
    congr 1
    rw [← Real.log_sqrt hK.det_pos.le, Real.exp_log (Real.sqrt_pos.mpr hK.det_pos), Real.sqrt_inv]
  have i : Integrable (fun z => Real.exp ((z ⬝ᵥ z - z ⬝ᵥ (K *ᵥ z)) / 2 + z ⬝ᵥ p)) (gauss r) := by
    refine ⟨c.measurable.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (Real.exp_pos _).le), l]
    exact ENNReal.ofReal_lt_top
  refine ⟨i, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (Real.exp_pos _).le) c.measurable.aestronglyMeasurable, l, ENNReal.toReal_ofReal (Real.exp_pos _).le]

theorem gauss_neg : MeasurePreserving (fun z : r → ℝ => -z) (gauss r) (gauss r) := by
  have one : MeasurePreserving (fun x : ℝ => -x) (gaussianReal 0 1) (gaussianReal 0 1) := ⟨measurable_neg, by rw [gaussianReal_map_neg, neg_zero]⟩
  exact measurePreserving_pi _ _ fun _ => one

section real
/-- The sum of the exponentials of the coordinates. -/
def burst (t : ℝ) (x : r → ℝ) : ℝ := ∑ β, (Real.exp (t * x β) + Real.exp (-t * x β))

theorem two_le_exp (x : ℝ) : 2 + x ^ 2 ≤ Real.exp x + Real.exp (-x) := by
  have h : x ^ 2 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 := by
    rcases le_total 0 x with hx | hx
    · have a := Real.self_le_sinh_iff.mpr (show 0 ≤ x / 2 by linarith)
      rw [Real.sinh_eq] at a
      exact pow_le_pow_left₀ hx (by linarith) 2
    · have a := Real.sinh_le_self_iff.mpr (show x / 2 ≤ 0 by linarith)
      rw [Real.sinh_eq] at a
      nlinarith
  have e1 : Real.exp x = Real.exp (x / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-x) = Real.exp (-(x / 2)) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by rw [← Real.exp_add]; simp
  rw [e1, e2]; nlinarith

theorem burst_sq (x : r → ℝ) : burst 1 x ^ 2 ≤ 2 * Fintype.card r * burst 2 x := by
  have c := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset r)) (f := fun β => Real.exp (1 * x β) + Real.exp (-1 * x β))
  rw [Finset.card_univ] at c
  refine c.trans ?_
  rw [mul_comm (2:ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  rw [burst, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  have h2 := two_le_exp (2 * x β)
  have e1 : Real.exp (2 * x β) = Real.exp (1 * x β) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e2 : Real.exp (-2 * x β) = Real.exp (-1 * x β) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (1 * x β) * Real.exp (-1 * x β) = 1 := by rw [← Real.exp_add]; simp
  have e4 : Real.exp (-(2 * x β)) = Real.exp (-2 * x β) := by congr 1; ring
  rw [e4] at h2
  nlinarith [sq_nonneg (x β)]

theorem burst_mono (x : r → ℝ) : burst 1 x ≤ burst 2 x := by
  refine Finset.sum_le_sum fun β _ => ?_
  have h1 := two_le_exp (x β)
  have e1 : Real.exp (2 * x β) = Real.exp (x β) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1
  have e2 : Real.exp (-2 * x β) = Real.exp (-x β) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have e3 : Real.exp (x β) * Real.exp (-x β) = 1 := by rw [← Real.exp_add]; simp
  rw [e1, e2, one_mul, neg_one_mul]
  nlinarith [sq_nonneg (x β), sq_nonneg (Real.exp (x β) - Real.exp (-x β)), Real.exp_pos (x β), Real.exp_pos (-x β)]

theorem burst_ge [Nonempty r] (x : r → ℝ) : 1 + ∑ β, x β ^ 2 ≤ burst 1 x := by
  have h : ∑ β, (2 + x β ^ 2) ≤ burst 1 x := Finset.sum_le_sum fun β _ => by rw [one_mul, neg_one_mul]; exact two_le_exp _
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have : (1:ℝ) ≤ Fintype.card r := by exact_mod_cast Fintype.card_pos
  linarith
end real

variable {Q : Mat r}

/-- The exponent. -/
def well (Q : Mat r) (W z : r → ℝ) : ℝ := z ⬝ᵥ W - z ⬝ᵥ (Q *ᵥ z) / 2

theorem well_cont (W : r → ℝ) : Continuous (well Q W) :=
  (continuous_id.dotProduct continuous_const).sub ((continuous_id.dotProduct (Continuous.matrix_mulVec continuous_const continuous_id)).div_const 2)

/-- The log integral over the whole space. -/
def crest (Q : Mat r) (W : r → ℝ) : ℝ := W ⬝ᵥ ((1 + Q)⁻¹ *ᵥ W) / 2 - Real.log (1 + Q).det / 2

theorem well_int (hQ : (1 + Q).PosDef) (W : r → ℝ) : Integrable (fun z => Real.exp (well Q W z)) (gauss r) ∧ ∫ z, Real.exp (well Q W z) ∂gauss r = Real.exp (crest Q W) := by
  have e (z : r → ℝ) : well Q W z = (z ⬝ᵥ z - z ⬝ᵥ ((1 + Q) *ᵥ z)) / 2 + z ⬝ᵥ W := by
    rw [well, add_mulVec, one_mulVec, dotProduct_add]; ring
  simp only [e]
  exact gauss_one hQ W

/-- The change of the exponent by one coordinate. -/
theorem crest_poke (hQ : (1 + Q).PosDef) (W : r → ℝ) (c : ℝ) (β : r) : crest Q (W + c • Pi.single β 1) = crest Q W + c * ((1 + Q)⁻¹ *ᵥ W) β + c ^ 2 * (1 + Q)⁻¹ β β / 2 := by
  have Ds : ((1 + Q)⁻¹)ᵀ = (1 + Q)⁻¹ := by
    have := hQ.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have h := frm_poke Ds (n := Unit) (fun _ => W) () β c
  simp only [frm, poke, Finset.univ_unique, Finset.sum_singleton, if_true] at h
  rw [crest, crest, h]; ring

/-- **The part outside the cube.** -/
theorem cube_miss (hQ : (1 + Q).PosDef) (W : r → ℝ) (R : ℝ) {d : ℝ} (hd : ∀ β, (1 + Q)⁻¹ β β ≤ d) :
    Real.exp (crest Q W) * (1 - Real.exp (-R) * (Real.exp (d / 2) * burst 1 ((1 + Q)⁻¹ *ᵥ W))) ≤ ∫ z in cube r R, Real.exp (well Q W z) ∂gauss r := by
  obtain ⟨I, v⟩ := well_int hQ W
  have o (c : ℝ) (hc : c ^ 2 = 1) (β : r) : Integrable (fun z : r → ℝ => Real.exp (-R) * Real.exp (well Q (W + c • Pi.single β 1) z)) (gauss r) ∧
      ∫ z : r → ℝ, Real.exp (-R) * Real.exp (well Q (W + c • Pi.single β 1) z) ∂gauss r ≤ Real.exp (crest Q W) * (Real.exp (-R) * (Real.exp (d / 2) * Real.exp (c * ((1 + Q)⁻¹ *ᵥ W) β))) := by
    obtain ⟨I', v'⟩ := well_int hQ (W + c • Pi.single β 1)
    refine ⟨I'.const_mul _, ?_⟩
    rw [integral_const_mul, v', crest_poke hQ, hc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [hd β])
  have p : ∫ z in (cube r R)ᶜ, Real.exp (well Q W z) ∂gauss r ≤ ∑ β, (∫ z : r → ℝ, Real.exp (-R) * Real.exp (well Q (W + (1:ℝ) • Pi.single β 1) z) ∂gauss r + ∫ z : r → ℝ, Real.exp (-R) * Real.exp (well Q (W + (-1:ℝ) • Pi.single β 1) z) ∂gauss r) := by
    have i1 (β : r) : Integrable (fun z : r → ℝ => Real.exp (-R) * Real.exp (well Q (W + (1:ℝ) • Pi.single β 1) z) + Real.exp (-R) * Real.exp (well Q (W + (-1:ℝ) • Pi.single β 1) z)) (gauss r) := (o 1 (by norm_num) β).1.add (o (-1) (by norm_num) β).1
    have e : ∑ β, (∫ z : r → ℝ, Real.exp (-R) * Real.exp (well Q (W + (1:ℝ) • Pi.single β 1) z) ∂gauss r + ∫ z : r → ℝ, Real.exp (-R) * Real.exp (well Q (W + (-1:ℝ) • Pi.single β 1) z) ∂gauss r) =
        ∫ z : r → ℝ, ∑ β, (Real.exp (-R) * Real.exp (well Q (W + (1:ℝ) • Pi.single β 1) z) + Real.exp (-R) * Real.exp (well Q (W + (-1:ℝ) • Pi.single β 1) z)) ∂gauss r := by
      rw [integral_finsetSum _ fun β _ => i1 β]
      exact Finset.sum_congr rfl fun β _ => (integral_add (o 1 (by norm_num) β).1 (o (-1) (by norm_num) β).1).symm
    rw [e, ← integral_indicator (cube_meas R).compl]
    refine integral_mono (I.indicator (cube_meas R).compl) (integrable_finsetSum _ fun β _ => i1 β) fun z => ?_
    have pos (β : r) : 0 ≤ Real.exp (-R) * Real.exp (well Q (W + (1:ℝ) • Pi.single β 1) z) + Real.exp (-R) * Real.exp (well Q (W + (-1:ℝ) • Pi.single β 1) z) := by positivity
    by_cases hz : z ∈ (cube r R)ᶜ
    · rw [indicator_of_mem hz]
      obtain ⟨β, hβ⟩ : ∃ β, R < |z β| := by simpa [cube] using hz
      refine le_trans ?_ (Finset.single_le_sum (f := fun β => Real.exp (-R) * Real.exp (well Q (W + (1:ℝ) • Pi.single β 1) z) + Real.exp (-R) * Real.exp (well Q (W + (-1:ℝ) • Pi.single β 1) z)) (fun β _ => pos β) (Finset.mem_univ β))
      have w (c : ℝ) : well Q (W + c • Pi.single β 1) z = well Q W z + c * z β := by
        simp only [well, dotProduct_add, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]; ring
      simp only [w, ← Real.exp_add]
      rcases lt_abs.mp hβ with h | h
      · exact le_add_of_le_of_nonneg (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le
      · exact le_add_of_nonneg_of_le (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith))
    · rw [indicator_of_notMem hz]
      exact Finset.sum_nonneg fun β _ => pos β
  have q : ∑ β, (∫ z : r → ℝ, Real.exp (-R) * Real.exp (well Q (W + (1:ℝ) • Pi.single β 1) z) ∂gauss r + ∫ z : r → ℝ, Real.exp (-R) * Real.exp (well Q (W + (-1:ℝ) • Pi.single β 1) z) ∂gauss r) ≤
      Real.exp (crest Q W) * (Real.exp (-R) * (Real.exp (d / 2) * burst 1 ((1 + Q)⁻¹ *ᵥ W))) := by
    simp only [burst, Finset.mul_sum]
    refine Finset.sum_le_sum fun β _ => ?_
    refine (add_le_add (o 1 (by norm_num) β).2 (o (-1) (by norm_num) β).2).trans (le_of_eq (by ring))
  have t := integral_add_compl (cube_meas (r := r) R) I
  rw [v] at t
  linarith [p.trans q]

/-- **A bound from below for every field.** -/
theorem cube_floor (W : r → ℝ) {R q : ℝ} (hR : 1 ≤ R) (hq : ∀ z ∈ cube r 1, z ⬝ᵥ (Q *ᵥ z) ≤ q) : Real.exp (-(q / 2)) * (gauss r).real (cube r 1) ≤ ∫ z in cube r R, Real.exp (well Q W z) ∂gauss r := by
  have sub : cube r 1 ⊆ cube r R := fun z hz α => (hz α).trans hR
  have fin (R : ℝ) : IntegrableOn (fun z => Real.exp (well Q W z)) (cube r R) (gauss r) := by
    have cp : IsCompact (cube r R) := by
      have : cube r R = Set.pi univ fun _ => Icc (-R) R := by ext z; simp only [cube, mem_ofPred_eq, mem_univ_pi, mem_Icc, abs_le]
      rw [this]
      exact isCompact_univ_pi fun _ => isCompact_Icc
    exact (well_cont W).rexp.continuousOn.integrableOn_compact cp
  refine le_trans ?_ (setIntegral_mono_set (fin R) (Eventually.of_forall fun _ => (Real.exp_pos _).le) (Eventually.of_forall sub))
  have pre : (fun z : r → ℝ => -z) ⁻¹' cube r 1 = cube r 1 := by ext z; simp [cube]
  have n : ∫ z in cube r 1, Real.exp (well Q W (-z)) ∂gauss r = ∫ z in cube r 1, Real.exp (well Q W z) ∂gauss r := by
    have m := gauss_neg (r := r)
    have := m.setIntegral_preimage_emb (MeasurableEquiv.neg (r → ℝ)).measurableEmbedding (fun z => Real.exp (well Q W z)) (cube r 1)
    rw [pre] at this
    exact this
  have fin' : IntegrableOn (fun z => Real.exp (well Q W (-z))) (cube r 1) (gauss r) := by
    have m := gauss_neg (r := r)
    have := (m.integrableOn_comp_preimage (MeasurableEquiv.neg (r → ℝ)).measurableEmbedding (f := fun z => Real.exp (well Q W z)) (s := cube r 1)).mpr (fin 1)
    rw [pre] at this
    exact this
  have low : ∫ _ in cube r 1, 2 * Real.exp (-(q / 2)) ∂gauss r ≤ ∫ z in cube r 1, (Real.exp (well Q W z) + Real.exp (well Q W (-z))) ∂gauss r := by
    refine setIntegral_mono_on (integrable_const _) ((fin 1).add fin') (cube_meas 1) fun z hz => ?_
    have a := two_le_exp (z ⬝ᵥ W)
    have b := Real.exp_le_exp.mpr (show -(q / 2) ≤ -(z ⬝ᵥ (Q *ᵥ z) / 2) by linarith [hq z hz])
    have e1 : Real.exp (well Q W z) = Real.exp (z ⬝ᵥ W) * Real.exp (-(z ⬝ᵥ (Q *ᵥ z) / 2)) := by rw [← Real.exp_add, well]; congr 1
    have e2 : Real.exp (well Q W (-z)) = Real.exp (-(z ⬝ᵥ W)) * Real.exp (-(z ⬝ᵥ (Q *ᵥ z) / 2)) := by
      rw [← Real.exp_add, well, mulVec_neg, neg_dotProduct, neg_dotProduct, dotProduct_neg, neg_neg]; congr 1
    rw [e1, e2, ← add_mul]
    exact mul_le_mul (by nlinarith [sq_nonneg (z ⬝ᵥ W)]) b (Real.exp_pos _).le (by positivity)
  have e3 : ∫ z in cube r 1, (Real.exp (well Q W z) + Real.exp (well Q W (-z))) ∂gauss r = 2 * ∫ z in cube r 1, Real.exp (well Q W z) ∂gauss r := by
    rw [integral_add (fin 1) fin', n, two_mul]
  have e4 : ∫ _ in cube r 1, 2 * Real.exp (-(q / 2)) ∂gauss r = 2 * (Real.exp (-(q / 2)) * (gauss r).real (cube r 1)) := by rw [setIntegral_const, smul_eq_mul]; ring
  rw [e3, e4] at low
  exact le_of_mul_le_mul_left low two_pos

/-- **The log integral over a cube.** -/
theorem cube_low [Nonempty r] (hQ : (1 + Q).PosDef) {d₀ d₁ d₂ q R : ℝ} (hR : 1 ≤ R) (h0 : |Real.log (1 + Q).det| ≤ d₀) (h1 : ∀ β, (1 + Q)⁻¹ β β ≤ d₁) (h2 : ∀ x : r → ℝ, x ⬝ᵥ ((1 + Q) *ᵥ x) ≤ d₂ * ∑ β, x β ^ 2) (d0 : 0 ≤ d₂) (q0 : 0 ≤ q)
    (hq : ∀ z ∈ cube r 1, z ⬝ᵥ (Q *ᵥ z) ≤ q) (hp : 0 < (gauss r).real (cube r 1)) (W : r → ℝ) :
    crest Q W - (Real.exp (d₁ / 2) * (2 + 4 * Fintype.card r * (d₀ + d₂ + q - Real.log ((gauss r).real (cube r 1))))) * Real.exp (-R) * burst 2 ((1 + Q)⁻¹ *ᵥ W) ≤
      Real.log (∫ z in cube r R, Real.exp (well Q W z) ∂gauss r) := by
  set x := (1 + Q)⁻¹ *ᵥ W with hx
  set J := ∫ z in cube r R, Real.exp (well Q W z) ∂gauss r with hJ
  set g := (gauss r).real (cube r 1) with hg
  have g1 : Real.log g ≤ 0 := Real.log_nonpos hp.le (by rw [hg]; exact measureReal_le_one)
  have m := cube_miss hQ W R h1
  have fl := cube_floor (Q := Q) W hR hq
  rw [← hx, ← hJ] at m
  rw [← hJ, ← hg] at fl
  have J0 : 0 < J := (mul_pos (Real.exp_pos _) hp).trans_le fl
  set S := burst 1 x with hS
  have S1 : 1 + ∑ β, x β ^ 2 ≤ S := burst_ge x
  have sq0 : 0 ≤ ∑ β, x β ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have mono : S ≤ burst 2 x := burst_mono x
  have sqr : S ^ 2 ≤ 2 * Fintype.card r * burst 2 x := burst_sq x
  have d0' : 0 ≤ d₀ := (abs_nonneg _).trans h0
  set c := d₀ + d₂ + q - Real.log g with hc
  have c0 : 0 ≤ c := by linarith
  set ψ := Real.exp (-R) * (Real.exp (d₁ / 2) * S) with hψ
  have k0 : (0:ℝ) ≤ Fintype.card r := Nat.cast_nonneg _
  have e0 : 0 < Real.exp (-R) * Real.exp (d₁ / 2) := by positivity
  have S0 : 0 ≤ S := by linarith
  have ψ0 : 0 ≤ ψ := by rw [hψ]; positivity
  have B0 : 0 ≤ burst 2 x := by linarith
  by_cases h : ψ ≤ 1 / 2
  · have l := Real.log_le_log (mul_pos (Real.exp_pos _) (by linarith)) m
    rw [Real.log_mul (Real.exp_pos _).ne' (by linarith), Real.log_exp] at l
    have t : -(2 * ψ) ≤ Real.log (1 - ψ) := by
      have a := Real.one_sub_inv_le_log_of_pos (show 0 < 1 - ψ by linarith)
      refine le_trans ?_ a
      rw [neg_le_sub_iff_le_add, inv_le_iff_one_le_mul₀ (by linarith)]
      nlinarith
    have t2 : 2 * ψ ≤ (Real.exp (d₁ / 2) * (2 + 4 * Fintype.card r * c)) * Real.exp (-R) * burst 2 x := by
      have a1 : ψ ≤ (Real.exp (-R) * Real.exp (d₁ / 2)) * burst 2 x := by rw [hψ, ← mul_assoc]; exact mul_le_mul_of_nonneg_left mono e0.le
      have a2 : 0 ≤ (Real.exp (-R) * Real.exp (d₁ / 2)) * burst 2 x * (4 * Fintype.card r * c) := by positivity
      nlinarith
    linarith
  · push Not at h
    have l := Real.log_le_log (mul_pos (Real.exp_pos _) hp) fl
    rw [Real.log_mul (Real.exp_pos _).ne' hp.ne', Real.log_exp] at l
    have u : IsUnit (1 + Q).det := isUnit_iff_ne_zero.mpr hQ.det_pos.ne'
    have cr : crest Q W ≤ d₂ * ∑ β, x β ^ 2 + d₀ := by
      have e : W ⬝ᵥ ((1 + Q)⁻¹ *ᵥ W) = x ⬝ᵥ ((1 + Q) *ᵥ x) := by
        rw [hx, mulVec_mulVec, mul_nonsing_inv _ u, one_mulVec, dotProduct_comm]
      rw [crest, e]
      have := h2 x
      have b := (abs_le.mp h0).1
      have : 0 ≤ d₂ * ∑ β, x β ^ 2 := mul_nonneg d0 sq0
      linarith
    have t1 : crest Q W - Real.log J ≤ c * S := by nlinarith [mul_nonneg d0 sq0, mul_nonneg d0' sq0, mul_nonneg q0 sq0, mul_nonneg c0 sq0]
    have t2 : c * S ≤ c * S * (2 * ψ) := le_mul_of_one_le_right (mul_nonneg c0 (by linarith)) (by linarith)
    have t3 : c * S * (2 * ψ) = 2 * c * (Real.exp (-R) * Real.exp (d₁ / 2)) * S ^ 2 := by rw [hψ]; ring
    have t4 : 2 * c * (Real.exp (-R) * Real.exp (d₁ / 2)) * S ^ 2 ≤ 2 * c * (Real.exp (-R) * Real.exp (d₁ / 2)) * (2 * Fintype.card r * burst 2 x) := mul_le_mul_of_nonneg_left sqr (by positivity)
    have t5 : 0 ≤ (Real.exp (-R) * Real.exp (d₁ / 2)) * burst 2 x := by positivity
    nlinarith
end Projection.Gibbs
#print axioms Projection.Gibbs.cube_low
