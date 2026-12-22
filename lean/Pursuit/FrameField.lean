import Pursuit.Polar
import Pursuit.SceneNear
/-! **A linear field on a frame.** For a fixed field the integral over the frames is bounded by a
Gaussian integral, up to a small multiple of the dimension and of the square of the field. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Kronecker MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r] {N : ℕ}

theorem trace_sq_nonneg {n : Type} [Fintype n] (A : Matrix n r ℝ) : 0 ≤ (Aᵀ * A).trace := by
  simp only [trace, diag_apply, mul_apply, transpose_apply]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- The inequality between means for the trace product. -/
theorem trace_mean {n : Type} [Fintype n] (A B : Matrix n r ℝ) {δ : ℝ} (hδ : 0 < δ) : |(Aᵀ * B).trace| ≤ (δ * (Aᵀ * A).trace + (Bᵀ * B).trace / δ) / 2 := by
  have a := trace_sq_nonneg (δ • A - B)
  have b := trace_sq_nonneg (δ • A + B)
  have c : (Bᵀ * A).trace = (Aᵀ * B).trace := by rw [← trace_transpose, transpose_mul, transpose_transpose]
  simp only [transpose_sub, transpose_add, transpose_smul, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_sub, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, trace_sub, trace_add, trace_smul, smul_eq_mul, c] at a b
  have e : δ * ((δ * (Aᵀ * A).trace + (Bᵀ * B).trace / δ) / 2) = (δ ^ 2 * (Aᵀ * A).trace + (Bᵀ * B).trace) / 2 := by field_simp
  refine abs_le.mpr ⟨?_, ?_⟩
  · refine le_of_mul_le_mul_left (a := δ) ?_ hδ
    rw [mul_neg, e]; linarith
  · refine le_of_mul_le_mul_left (a := δ) ?_ hδ
    rw [e]; linarith

/-- Square roots are closer to the identity. -/
theorem half_near {k : Mat r} (hk : 0 ≤ k) : ((1 - k)ᵀ * (1 - k)).trace ≤ ((k * k - 1)ᵀ * (k * k - 1)).trace := by
  have s : kᵀ = k := by simpa using (nonneg_iff_posSemidef.mp hk).isHermitian.eq
  have s' : (1 - k)ᵀ = 1 - k := by rw [transpose_sub, transpose_one, s]
  have p : 0 ≤ (k + k) + k * k := by
    have : 0 ≤ k * k := by
      have := nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self k)
      rwa [conjTranspose_eq_transpose_of_trivial, s] at this
    exact add_nonneg (add_nonneg hk hk) this
  have q := (nonneg_iff_posSemidef.mp p).conjTranspose_mul_mul_same (1 - k)
  rw [conjTranspose_eq_transpose_of_trivial, s'] at q
  have t := q.trace_nonneg
  have e : (k * k - 1)ᵀ * (k * k - 1) = (1 - k)ᵀ * (1 - k) + (1 - k) * (k + k + k * k) * (1 - k) := by
    rw [s', transpose_sub, transpose_mul, s, transpose_one]; noncomm_ring
  rw [e, trace_add]; linarith

/-- The event that the Gram matrix is near a multiple of the identity. -/
def tight (N : ℕ) (δ : ℝ) : Set (Mat r) := {K | 0 ≤ K ∧ (((N:ℝ)⁻¹ • K - 1)ᵀ * ((N:ℝ)⁻¹ • K - 1)).trace ≤ δ ^ 2}

theorem tight_closed (N : ℕ) (δ : ℝ) : IsClosed (tight (r := r) N δ) := by
  let _ : OrderClosedTopology (Mat r) := cone_closed
  have c' : Continuous fun K : Mat r => (N:ℝ)⁻¹ • K := continuous_const_smul _
  have c : Continuous fun K : Mat r => (N:ℝ)⁻¹ • K - 1 := c'.sub continuous_const
  exact (isClosed_le continuous_const continuous_id).inter (isClosed_le (c.matrix_transpose.matrix_mul c).matrix_trace continuous_const)

/-- Such a matrix is positive definite. -/
theorem tight_pos (hN : 0 < N) {δ : ℝ} (hδ : δ < 1) (δ0 : 0 < δ) {K : Mat r} (h : K ∈ tight N δ) : K.PosDef := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  refine PosDef.of_dotProduct_mulVec_pos (nonneg_iff_posSemidef.mp h.1).isHermitian fun x hx => ?_
  set D : Mat r := (N:ℝ)⁻¹ • K - 1 with hD
  have xx : 0 < x ⬝ᵥ x := by
    have := dotProduct_star_self_pos_iff.mpr hx
    simpa using this
  -- the quadratic form of the difference
  have cs : |x ⬝ᵥ (D *ᵥ x)| ≤ δ * (x ⬝ᵥ x) := by
    have a : x ⬝ᵥ (D *ᵥ x) = ((vecMulVec x x)ᵀ * D).trace := by
      simp only [trace, diag_apply, mul_apply, transpose_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have b : ((vecMulVec x x)ᵀ * vecMulVec x x).trace = (x ⬝ᵥ x) ^ 2 := by
      simp only [trace, diag_apply, mul_apply, transpose_apply, vecMulVec_apply, dotProduct, sq, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have c := trace_mean (vecMulVec x x) D (div_pos δ0 xx)
    rw [← a, b] at c
    refine c.trans ?_
    have d : (Dᵀ * D).trace / (δ / (x ⬝ᵥ x)) ≤ δ ^ 2 / (δ / (x ⬝ᵥ x)) := div_le_div_of_nonneg_right h.2 (div_pos δ0 xx).le
    have e : δ ^ 2 / (δ / (x ⬝ᵥ x)) = δ * (x ⬝ᵥ x) := by field_simp
    have f : δ / (x ⬝ᵥ x) * (x ⬝ᵥ x) ^ 2 = δ * (x ⬝ᵥ x) := by field_simp
    rw [e] at d
    rw [f]; linarith
  have e : x ⬝ᵥ (K *ᵥ x) = N * (x ⬝ᵥ x + x ⬝ᵥ (D *ᵥ x)) := by
    have : K = (N:ℝ) • (1 + D) := by rw [hD, add_sub_cancel, smul_smul, mul_inv_cancel₀ N0.ne', one_smul]
    rw [this, smul_mulVec, dotProduct_smul, add_mulVec, one_mulVec, dotProduct_add, smul_eq_mul]
  have := (abs_le.mp cs).1
  rw [star_trivial, e]
  exact mul_pos N0 (by nlinarith)

/-- The exponent of the Gaussian integral. -/
theorem expo_eq (b : Mat r) (w : Matrix (Fin N) r ℝ) (y : Fin N × r → ℝ) :
    ∑ a, ((line y a ⬝ᵥ line y a - line y a ⬝ᵥ (b *ᵥ line y a)) / 2 + line y a ⬝ᵥ line (fun q => w q.1 q.2) a) = (wᵀ * arr y).trace - ((b - 1) * gram y).trace / 2 := by
  have a : ∑ a, line y a ⬝ᵥ line (fun q => w q.1 q.2) a = (wᵀ * arr y).trace := by
    simp only [trace, diag_apply, mul_apply, transpose_apply, line, dotProduct, arr, of_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
  have c (B : Mat r) : ∑ a, line y a ⬝ᵥ (B *ᵥ line y a) = (B * gram y).trace := by
    simp only [trace, diag_apply, gram, mul_apply, transpose_apply, line, dotProduct, arr, of_apply, mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring
  have d : ∑ a, line y a ⬝ᵥ line y a = (gram y).trace := by have := c 1; simpa using this
  rw [Finset.sum_add_distrib, a, ← Finset.sum_div, Finset.sum_sub_distrib, c, d, Matrix.sub_mul, trace_sub, Matrix.one_mul]
  ring

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)] [SecondCountableTopology (Matrix (Fin N) r ℝ)]
  [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

set_option maxHeartbeats 1000000 in
/-- **The bound for a fixed field.** -/
theorem field_le (hN : 0 < N) {b : Mat r} (hb : b.PosDef) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) {ρ : Measure (St N r)} [IsProbabilityMeasure ρ] (inv : Rotation.Invariant (ρ.map fr)) (w : Matrix (Fin N) r ℝ)
    (hp : 0 < (gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) :
    Real.log (∫ u, Real.exp (√N * (wᵀ * fr u).trace) ∂ρ) ≤ (wᵀ * w * (b⁻¹ + δ • (1 : Mat r))).trace / 2 +
      N * ((b - 1).trace / 2 - Real.log b.det / 2 + δ * (3 + ((b - 1)ᵀ * (b - 1)).trace) / 4) - Real.log ((gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have s0 : 0 < √(N:ℝ) := Real.sqrt_pos.mpr N0
  have ss : √(N:ℝ) * √(N:ℝ) = N := Real.mul_self_sqrt N0.le
  set A : Set (Fin N × r → ℝ) := {G | gram G ∈ tight N δ} with hA
  set β2 : ℝ := ((b - 1)ᵀ * (b - 1)).trace with hβ
  obtain ⟨g, mg, hg⟩ := exists_half (r := r)
  have mv : Measurable fun K : Mat r => (g K)⁻¹ := by
    have d : Measurable fun K : Mat r => (g K).det := (continuous_id.matrix_det).measurable.comp mg
    have a : Measurable fun K : Mat r => (g K).adjugate := (continuous_id.matrix_adjugate).measurable.comp mg
    have e : (fun K : Mat r => (g K)⁻¹) = fun K => (g K).det⁻¹ • (g K).adjugate := by funext K; rw [Matrix.inv_def, Ring.inverse_eq_inv]
    rw [e]
    exact (continuous_fst.smul continuous_snd).measurable.comp (d.inv.prodMk a)
  have cv : Measurable fun G : Fin N × r → ℝ => arr G * (g (gram G))⁻¹ :=
    (continuous_fst.matrix_mul continuous_snd).measurable.comp (arr_cont.measurable.prodMk (mv.comp gram_cont.measurable))
  -- facts on the event
  have fact (K : Mat r) (hK : K ∈ tight N δ) : (g K)ᵀ = g K ∧ (g K)⁻¹ * g K = 1 ∧ g K * (g K)⁻¹ = 1 := by
    obtain ⟨h1, h2⟩ := hg K hK.1
    have s : (g K)ᵀ = g K := by simpa using (nonneg_iff_posSemidef.mp h1).isHermitian.eq
    have d : IsUnit (g K).det := by
      refine isUnit_iff_ne_zero.mpr fun h => (tight_pos hN δ1 δ0 hK).det_pos.ne' ?_
      rw [← h2, det_mul, h, zero_mul]
    exact ⟨s, nonsing_inv_mul _ d, mul_nonsing_inv _ d⟩
  have hv (K : Mat r) (hK : K ∈ tight N δ) : ((g K)⁻¹)ᵀ * K * (g K)⁻¹ = 1 := by
    obtain ⟨s, i1, i2⟩ := fact K hK
    have h2 := (hg K hK.1).2
    calc ((g K)⁻¹)ᵀ * K * (g K)⁻¹ = (g K)⁻¹ * (g K * g K) * (g K)⁻¹ := by rw [transpose_nonsing_inv, s, h2]
      _ = ((g K)⁻¹ * g K) * (g K * (g K)⁻¹) := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [i1, i2, Matrix.one_mul]
  have mfr : Measurable (fr : St N r → Matrix (Fin N) r ℝ) := fr_all
  have : IsProbabilityMeasure (ρ.map fr) := Measure.isProbabilityMeasure_map mfr.aemeasurable
  have cF : Continuous fun U : Matrix (Fin N) r ℝ => Real.exp (√N * (wᵀ * U).trace) := (continuous_const.mul (continuous_const.matrix_mul continuous_id).matrix_trace).rexp
  have pol := polar (tight_closed N δ).measurableSet cv hv inv (F := fun U => ENNReal.ofReal (Real.exp (√N * (wᵀ * U).trace))) cF.measurable.ennreal_ofReal
  have mA : MeasurableSet A := gram_cont.measurable (tight_closed N δ).measurableSet
  -- the exponent on the event
  let c : ℝ := (δ * (wᵀ * w).trace + N * δ) / 2 + N * (b - 1).trace / 2 + N * (δ * β2 + δ) / 4
  have low (G : Fin N × r → ℝ) (hG : G ∈ A) : √N * (wᵀ * (arr G * (g (gram G))⁻¹)).trace - c ≤ (wᵀ * arr G).trace - ((b - 1) * gram G).trace / 2 := by
    set K := gram G with hK
    have hK' : K ∈ tight N δ := hG
    obtain ⟨s, i1, i2⟩ := fact K hK'
    obtain ⟨h1, h2⟩ := hg K hK'.1
    set k := g K with hk
    set U : Matrix (Fin N) r ℝ := arr G * k⁻¹ with hU
    have UU : Uᵀ * U = 1 := by
      rw [hU, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (arr G)ᵀ, ← Matrix.mul_assoc]
      exact hv K hK'
    have GU : arr G = U * k := by rw [hU, Matrix.mul_assoc, i1, Matrix.mul_one]
    -- the first part
    let κ : Mat r := (√(N:ℝ))⁻¹ • k
    have κ0 : 0 ≤ κ := smul_nonneg (inv_nonneg.mpr s0.le) h1
    have κκ : κ * κ = (N:ℝ)⁻¹ • K := by
      simp only [κ]
      rw [Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, ← mul_inv, ss]
    have n1 := half_near κ0
    rw [κκ] at n1
    have n2 := n1.trans hK'.2
    have p1 : √N * (wᵀ * U).trace - (wᵀ * arr G).trace = (wᵀ * (U * (√(N:ℝ) • (1 - κ)))).trace := by
      have : √(N:ℝ) • (1 - κ) = √(N:ℝ) • (1 : Mat r) - k := by simp only [κ]; rw [smul_sub, smul_smul, mul_inv_cancel₀ s0.ne', one_smul]
      rw [this, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, ← GU, Matrix.mul_sub, trace_sub, Matrix.mul_smul, trace_smul, smul_eq_mul]
    have p2 : ((U * (√(N:ℝ) • (1 - κ)))ᵀ * (U * (√(N:ℝ) • (1 - κ)))).trace = (N:ℝ) * ((1 - κ)ᵀ * (1 - κ)).trace := by
      rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᵀ, UU, Matrix.one_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ss, trace_smul, smul_eq_mul]
    have p3 := (abs_le.mp (trace_mean w (U * (√(N:ℝ) • (1 - κ))) δ0)).2
    rw [p2, ← p1] at p3
    have p4 : (N:ℝ) * ((1 - κ)ᵀ * (1 - κ)).trace / δ ≤ N * δ := by
      rw [div_le_iff₀ δ0]
      calc (N:ℝ) * ((1 - κ)ᵀ * (1 - κ)).trace ≤ N * δ ^ 2 := mul_le_mul_of_nonneg_left n2 N0.le
        _ = N * δ * δ := by ring
    -- the second part
    have q1 : ((b - 1) * K).trace = N * (b - 1).trace + N * (((b - 1)ᵀ)ᵀ * ((N:ℝ)⁻¹ • K - 1)).trace := by
      have : K = (N:ℝ) • (1 + ((N:ℝ)⁻¹ • K - 1)) := by rw [add_sub_cancel, smul_smul, mul_inv_cancel₀ N0.ne', one_smul]
      conv_lhs => rw [this]
      rw [Matrix.mul_smul, trace_smul, Matrix.mul_add, trace_add, Matrix.mul_one, transpose_transpose, smul_eq_mul, mul_add]
    have q2 := (abs_le.mp (trace_mean ((b - 1)ᵀ) ((N:ℝ)⁻¹ • K - 1) δ0)).2
    have q3 : (((b - 1)ᵀ)ᵀ * (b - 1)ᵀ).trace = β2 := by rw [hβ, transpose_transpose, trace_mul_comm]
    have q4 : (((N:ℝ)⁻¹ • K - 1)ᵀ * ((N:ℝ)⁻¹ • K - 1)).trace / δ ≤ δ := by
      rw [div_le_iff₀ δ0]; exact hK'.2.trans (le_of_eq (sq δ))
    rw [q3] at q2
    have q5 : (((b - 1)ᵀ)ᵀ * ((N:ℝ)⁻¹ • K - 1)).trace ≤ (δ * β2 + δ) / 2 := q2.trans (by linarith)
    have q6 := mul_le_mul_of_nonneg_left q5 N0.le
    rw [q1]
    simp only [c]
    linarith
  -- the Gaussian integral
  have quad := gauss_quad (n := Fin N) hb fun q => w q.1 q.2
  simp only [expo_eq] at quad
  have low' : ENNReal.ofReal (Real.exp (-c)) * (gauss (Fin N × r) A * ∫⁻ U, ENNReal.ofReal (Real.exp (√N * (wᵀ * U).trace)) ∂ρ.map fr) ≤
      ENNReal.ofReal (√((b.det)⁻¹) ^ Fintype.card (Fin N) * Real.exp ((∑ a, line (fun q => w q.1 q.2) a ⬝ᵥ (b⁻¹ *ᵥ line (fun q => w q.1 q.2) a)) / 2)) := by
    have mc : Measurable fun G : Fin N × r → ℝ => ENNReal.ofReal (Real.exp (√N * (wᵀ * (arr G * (g (gram G))⁻¹)).trace)) := by
      have := (cF.measurable.comp cv).ennreal_ofReal
      simp only [Function.comp_def] at this
      exact this
    rw [← quad, ← pol, ← lintegral_const_mul _ mc]
    refine (lintegral_mono_ae ?_).trans (setLIntegral_le_lintegral A _)
    filter_upwards [ae_restrict_mem mA] with G hG
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by linarith [low G hG]))
  -- back to real numbers
  have bd : ∃ B, ∀ u : St N r, |√N * (wᵀ * fr u).trace| ≤ B := by
    refine ⟨√N * (((wᵀ * w).trace + Fintype.card r) / 2), fun u => ?_⟩
    rw [abs_mul, abs_of_pos s0]
    refine mul_le_mul_of_nonneg_left ((trace_mean w (fr u) one_pos).trans (le_of_eq ?_)) s0.le
    rw [fr_unit, trace_one]; ring
  obtain ⟨B, hB⟩ := bd
  have me : Measurable fun u : St N r => Real.exp (√N * (wᵀ * fr u).trace) := cF.measurable.comp mfr
  have ie : Integrable (fun u : St N r => Real.exp (√N * (wᵀ * fr u).trace)) ρ := by
    refine Integrable.of_bound me.aestronglyMeasurable (Real.exp B) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact Real.exp_le_exp.mpr (abs_le.mp (hB u)).2
  set Z : ℝ := ∫ u, Real.exp (√N * (wᵀ * fr u).trace) ∂ρ with hZ
  have Z0 : 0 < Z := integral_exp_pos ie
  have eZ : ∫⁻ U, ENNReal.ofReal (Real.exp (√N * (wᵀ * U).trace)) ∂ρ.map fr = ENNReal.ofReal Z := by
    rw [lintegral_map cF.measurable.ennreal_ofReal mfr, ofReal_integral_eq_lintegral_ofReal ie (Eventually.of_forall fun _ => (Real.exp_pos _).le)]
  have rr : Real.exp (-c) * ((gauss (Fin N × r)).real A * Z) ≤ √((b.det)⁻¹) ^ N * Real.exp ((wᵀ * w * b⁻¹).trace / 2) := by
    rw [eZ, ← ofReal_measureReal (measure_ne_top _ _), ← ENNReal.ofReal_mul measureReal_nonneg, ← ENNReal.ofReal_mul (Real.exp_pos _).le, Fintype.card_fin] at low'
    have t : ∑ a, line (fun q : Fin N × r => w q.1 q.2) a ⬝ᵥ (b⁻¹ *ᵥ line (fun q => w q.1 q.2) a) = (wᵀ * w * b⁻¹).trace := by
      rw [trace_mul_comm]
      simp only [trace, diag_apply, mul_apply, transpose_apply, line, dotProduct, mulVec, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring
    rw [t] at low'
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp low'
  have d0 := hb.det_pos
  have q0 : 0 < √((b.det)⁻¹) := Real.sqrt_pos.mpr (inv_pos.mpr d0)
  have l := Real.log_le_log (mul_pos (Real.exp_pos _) (mul_pos hp Z0)) rr
  rw [Real.log_mul (Real.exp_pos _).ne' (mul_pos hp Z0).ne', Real.log_mul hp.ne' Z0.ne', Real.log_exp, Real.log_mul (pow_pos q0 _).ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_pow, Real.log_sqrt (inv_pos.mpr d0).le, Real.log_inv] at l
  have t : (wᵀ * w * (b⁻¹ + δ • (1 : Mat r))).trace = (wᵀ * w * b⁻¹).trace + δ * (wᵀ * w).trace := by
    rw [Matrix.mul_add, trace_add, Matrix.mul_smul, trace_smul, Matrix.mul_one, smul_eq_mul]
  rw [t]
  simp only [c] at l
  linarith
end Projection.Gibbs
#print axioms Projection.Gibbs.field_le
