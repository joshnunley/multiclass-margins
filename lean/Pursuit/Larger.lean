import Pursuit.OneMore
import Pursuit.Grid
/-! **The larger frame from the smaller one.** A Gaussian array with one more row gives a frame of
dimension one larger. On an event of large probability its overlaps differ from those of the frame of
the smaller array by a term of order one over the dimension, which is computed. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Kronecker MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r] {N : ℕ}

section norms
/-- The operator norm is at most the root of the sum of squares. -/
theorem norm_frob {A : Mat r} {c : ℝ} (c0 : 0 ≤ c) (h : (Aᵀ * A).trace ≤ c ^ 2) : ‖A‖ ≤ c := by
  have p : 0 ≤ Aᵀ * A := by
    have := nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self A)
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  have e : ‖Aᵀ * A‖ = ‖A‖ * ‖A‖ := by
    have := CStarRing.norm_star_mul_self (x := A)
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  have := (Projection.Pressure.norm_trace p).trans h
  rw [e] at this
  exact abs_le_of_sq_le_sq' (by nlinarith) c0 |>.2

theorem outer_trace (z z' : r → ℝ) : ((vecMulVec z z')ᵀ * vecMulVec z z').trace = (z ⬝ᵥ z) * (z' ⬝ᵥ z') := by
  simp only [trace, diag_apply, mul_apply, transpose_apply, vecMulVec_apply, dotProduct, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem outer_norm {z z' : r → ℝ} {c : ℝ} (hz : z ⬝ᵥ z ≤ c) (hz' : z' ⬝ᵥ z' ≤ c) : ‖vecMulVec z z'‖ ≤ c := by
  have n (z : r → ℝ) : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  have c0 : 0 ≤ c := (n z).trans hz
  refine norm_frob c0 ?_
  rw [outer_trace, sq]
  exact mul_le_mul hz hz' (n z') c0

theorem outer_symm (z : r → ℝ) : (vecMulVec z z)ᵀ = vecMulVec z z := by
  ext i j; simp only [transpose_apply, vecMulVec_apply]; ring

theorem outer_pos (z : r → ℝ) : 0 ≤ vecMulVec z z := by
  refine nonneg_iff_posSemidef.mpr ?_
  have := posSemidef_vecMulVec_self_star z
  simpa using this
end norms

/-- The measurable square root that is used. -/
def half : Mat r → Mat r :=
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  (exists_half (r := r)).choose

theorem half_spec {K : Mat r} (hK : 0 ≤ K) : 0 ≤ half K ∧ half K * half K = K := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  exact (exists_half (r := r)).choose_spec.2 K hK

theorem half_symm {K : Mat r} (hK : 0 ≤ K) : (half K)ᵀ = half K := by simpa using (nonneg_iff_posSemidef.mp (half_spec hK).1).isHermitian.eq

theorem half_unit {K : Mat r} (hK : K.PosDef) : half K * (half K)⁻¹ = 1 ∧ (half K)⁻¹ * half K = 1 := by
  have h2 := (half_spec (nonneg_iff_posSemidef.mpr hK.posSemidef)).2
  have d : IsUnit (half K).det := by
    refine isUnit_iff_ne_zero.mpr fun h => hK.det_pos.ne' ?_
    rw [← h2, det_mul, h, zero_mul]
  exact ⟨mul_nonsing_inv _ d, nonsing_inv_mul _ d⟩

theorem half_white {K : Mat r} (hK : K.PosDef) : ((half K)⁻¹)ᵀ * K * (half K)⁻¹ = 1 := by
  have h0 := nonneg_iff_posSemidef.mpr hK.posSemidef
  obtain ⟨i2, i1⟩ := half_unit hK
  calc ((half K)⁻¹)ᵀ * K * (half K)⁻¹ = (half K)⁻¹ * (half K * half K) * (half K)⁻¹ := by rw [transpose_nonsing_inv, half_symm h0, (half_spec h0).2]
    _ = ((half K)⁻¹ * half K) * (half K * (half K)⁻¹) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [i1, i2, Matrix.one_mul]

/-- The frame of an array. -/
def polarOf (G : Fin N × r → ℝ) : Matrix (Fin N) r ℝ := arr G * (half (gram G))⁻¹

theorem polarOf_unit {G : Fin N × r → ℝ} (h : (gram G).PosDef) : (polarOf G)ᵀ * polarOf G = 1 := by
  rw [polarOf, transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (arr G)ᵀ, ← Matrix.mul_assoc]
  exact half_white h

/-- The product of two arrays in terms of their frames. -/
theorem polarOf_mul {G : Fin N × r → ℝ} (h : (gram G).PosDef) : arr G = polarOf G * half (gram G) := by
  rw [polarOf, Matrix.mul_assoc, (half_unit h).2, Matrix.mul_one]

/-- A frame as a state. -/
def St.mk (U : Matrix (Fin N) r ℝ) (h : Uᵀ * U = 1) : St N r := Subtype.mk (fun a γ => U a γ) h

theorem fr_mk (U : Matrix (Fin N) r ℝ) (h : Uᵀ * U = 1) : fr (St.mk U h) = U := rfl

open Classical in
/-- The state of an array. -/
def cast [Nonempty (St N r)] (G : Fin N × r → ℝ) : St N r := if h : (gram G).PosDef then St.mk (polarOf G) (polarOf_unit h) else Classical.arbitrary _

theorem cast_fr [Nonempty (St N r)] {G : Fin N × r → ℝ} (h : (gram G).PosDef) : fr (cast G) = polarOf G := by
  rw [cast, dif_pos h, fr_mk]

/-- An array with one more row. -/
def glue (p : (Fin N × r → ℝ) × (r → ℝ)) : Fin (N + 1) × r → ℝ := fun q => Fin.lastCases (motive := fun _ => ℝ) (p.2 q.2) (fun a => p.1 (a, q.2)) q.1

theorem glue_last (p : (Fin N × r → ℝ) × (r → ℝ)) (γ : r) : glue p (Fin.last N, γ) = p.2 γ := by simp [glue]
theorem glue_cast (p : (Fin N × r → ℝ) × (r → ℝ)) (a : Fin N) (γ : r) : glue p (a.castSucc, γ) = p.1 (a, γ) := by simp [glue]

theorem glue_mul (p p' : (Fin N × r → ℝ) × (r → ℝ)) : (arr (glue p))ᵀ * arr (glue p') = (arr p.1)ᵀ * arr p'.1 + vecMulVec p.2 p'.2 := by
  ext i j
  simp only [mul_apply, transpose_apply, arr, of_apply, Fin.sum_univ_castSucc, glue_last, glue_cast, Matrix.add_apply, vecMulVec_apply]

theorem glue_gram (p : (Fin N × r → ℝ) × (r → ℝ)) : gram (glue p) = gram p.1 + vecMulVec p.2 p.2 := glue_mul p p

theorem glue_meas : Measurable (glue (N := N) (r := r)) := measurable_pi_lambda _ fun q => by
  rcases q with ⟨a, γ⟩
  refine Fin.lastCases ?_ (fun a => ?_) a
  · simp only [glue_last]; exact (measurable_pi_apply γ).comp measurable_snd
  · simp only [glue_cast]; exact (measurable_pi_apply (a, γ)).comp measurable_fst

/-- The larger array is Gaussian. -/
theorem glue_law : MeasurePreserving (glue (N := N) (r := r)) ((gauss (Fin N × r)).prod (gauss r)) (gauss (Fin (N + 1) × r)) := by
  refine ⟨glue_meas, ?_⟩
  refine (Measure.pi_eq fun S hS => ?_).symm
  have e : glue ⁻¹' (univ.pi S) = (univ.pi fun q : Fin N × r => S (q.1.castSucc, q.2)) ×ˢ (univ.pi fun γ => S (Fin.last N, γ)) := by
    ext p
    simp only [mem_preimage, mem_univ_pi, mem_prod, Prod.forall]
    constructor
    · intro h
      exact ⟨fun a γ => by have := h a.castSucc γ; rwa [glue_cast] at this, fun γ => by have := h (Fin.last N) γ; rwa [glue_last] at this⟩
    · rintro ⟨h1, h2⟩ a γ
      refine Fin.lastCases ?_ (fun a => ?_) a
      · rw [glue_last]; exact h2 γ
      · rw [glue_cast]; exact h1 a γ
  rw [Measure.map_apply glue_meas (MeasurableSet.univ_pi hS), e, Measure.prod_prod, gauss, gauss, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type, Fintype.prod_prod_type, Fin.prod_univ_castSucc]

section overlaps
variable {δ c : ℝ}

/-- The larger Gram matrix is near a multiple of the identity. -/
theorem tight_more (hN : 0 < N) (δ0 : 0 < δ) {K : Mat r} (hK : K ∈ tight N δ) {z : r → ℝ} (hz : z ⬝ᵥ z ≤ c) (hc : c ≤ δ * N) : K + vecMulVec z z ∈ tight N (2 * δ) := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have z0 : 0 ≤ z ⬝ᵥ z := by simpa using dotProduct_star_self_nonneg z
  refine ⟨add_nonneg hK.1 (outer_pos z), ?_⟩
  set D : Mat r := (N:ℝ)⁻¹ • K - 1 with hD
  set X : Mat r := (N:ℝ)⁻¹ • vecMulVec z z with hX
  have e : (N:ℝ)⁻¹ • (K + vecMulVec z z) - 1 = D + X := by rw [smul_add, hD, hX]; abel
  have x : (Xᵀ * X).trace ≤ δ ^ 2 := by
    rw [hX, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, trace_smul, outer_trace, smul_eq_mul]
    have q : (N:ℝ)⁻¹ * (z ⬝ᵥ z) ≤ δ := by rw [inv_mul_le_iff₀ N0]; linarith
    have q0 : 0 ≤ (N:ℝ)⁻¹ * (z ⬝ᵥ z) := mul_nonneg (inv_nonneg.mpr N0.le) z0
    calc _ = ((N:ℝ)⁻¹ * (z ⬝ᵥ z)) * ((N:ℝ)⁻¹ * (z ⬝ᵥ z)) := by ring
      _ ≤ δ ^ 2 := by rw [sq]; exact mul_le_mul q q q0 δ0.le
  have m := (abs_le.mp (trace_mean D X one_pos)).2
  have s : (Xᵀ * D).trace = (Dᵀ * X).trace := by rw [← trace_transpose, transpose_mul, transpose_transpose]
  have t : ((D + X)ᵀ * (D + X)).trace = (Dᵀ * D).trace + 2 * (Dᵀ * X).trace + (Xᵀ * X).trace := by
    rw [transpose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add, trace_add, trace_add, trace_add, s]; ring
  have h2 : (Dᵀ * D).trace ≤ δ ^ 2 := hK.2
  rw [e, t]
  nlinarith

/-- The scaled root of a matrix near a multiple of the identity. -/
theorem half_scaled (hN : 0 < N) (δ0 : 0 < δ) {K : Mat r} (hK : K ∈ tight N δ) :
    ((√(N:ℝ))⁻¹ • half K) * ((√(N:ℝ))⁻¹ • half K) = (N:ℝ)⁻¹ • K ∧ ‖(√(N:ℝ))⁻¹ • half K - 1‖ ≤ δ := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have s0 : 0 < √(N:ℝ) := Real.sqrt_pos.mpr N0
  obtain ⟨h1, h2⟩ := half_spec hK.1
  have a : ((√(N:ℝ))⁻¹ • half K) * ((√(N:ℝ))⁻¹ • half K) = (N:ℝ)⁻¹ • K := by
    rw [Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul, ← mul_inv, Real.mul_self_sqrt N0.le]
  refine ⟨a, ?_⟩
  have n := half_near (smul_nonneg (inv_nonneg.mpr s0.le) h1)
  rw [a] at n
  rw [norm_sub_rev]
  exact norm_frob δ0.le (n.trans hK.2)

/-- **The overlaps of the larger frames.** -/
theorem larger_overlap (hN : 0 < N) (δ0 : 0 < δ) (hδ : δ ≤ 1 / 8) {p p' : (Fin N × r → ℝ) × (r → ℝ)} (h : gram p.1 ∈ tight N δ) (h' : gram p'.1 ∈ tight N δ)
    (hz : p.2 ⬝ᵥ p.2 ≤ c) (hz' : p'.2 ⬝ᵥ p'.2 ≤ c) (hc : c ≤ δ * N) (hR : ‖(polarOf p.1)ᵀ * polarOf p'.1‖ ≤ 1) :
    ‖(N:ℝ) • ((polarOf (glue p))ᵀ * polarOf (glue p') - (polarOf p.1)ᵀ * polarOf p'.1) -
      (vecMulVec p.2 p'.2 - (1 / 2 : ℝ) • (vecMulVec p.2 p.2 * ((polarOf p.1)ᵀ * polarOf p'.1)) - (1 / 2 : ℝ) • ((polarOf p.1)ᵀ * polarOf p'.1 * vecMulVec p'.2 p'.2))‖ ≤ 52 * δ * c := by
  have N0 : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have s0 : 0 < √(N:ℝ) := Real.sqrt_pos.mpr N0
  have c0 : 0 ≤ c := le_trans (by simpa using dotProduct_star_self_nonneg p.2) hz
  set R : Mat r := (polarOf p.1)ᵀ * polarOf p'.1 with hRd
  set t : ℝ := (√(N:ℝ))⁻¹ with ht
  have t0 : t ≠ 0 := (inv_pos.mpr s0).ne'
  have tt : t * t = (N:ℝ)⁻¹ := by rw [ht, ← mul_inv, Real.mul_self_sqrt N0.le]
  -- one array
  have one {q : (Fin N × r → ℝ) × (r → ℝ)} (hq : gram q.1 ∈ tight N δ) (hz : q.2 ⬝ᵥ q.2 ≤ c) :
      ∃ A B : Mat r, half (gram q.1) = (t⁻¹ : ℝ) • A ∧ (half (gram (glue q)))⁻¹ = t • B⁻¹ ∧ B * B = A * A + (N:ℝ)⁻¹ • vecMulVec q.2 q.2 ∧ B * B⁻¹ = 1 ∧ ‖A - 1‖ ≤ 2 * δ ∧ ‖B - 1‖ ≤ 2 * δ := by
    have more := tight_more hN δ0 hq hz hc
    obtain ⟨a1, a2⟩ := half_scaled hN δ0 hq
    obtain ⟨b1, b2⟩ := half_scaled hN (by linarith) more
    have pd := tight_pos hN (by linarith) (by linarith) more
    obtain ⟨u1, u2⟩ := half_unit pd
    have i : (t • half (gram q.1 + vecMulVec q.2 q.2)) * (t⁻¹ • (half (gram q.1 + vecMulVec q.2 q.2))⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ t0, one_smul, u1]
    have i' := inv_eq_right_inv i
    refine ⟨t • half (gram q.1), t • half (gram q.1 + vecMulVec q.2 q.2), ?_, ?_, ?_, ?_, a2.trans (by linarith), b2⟩
    · rw [smul_smul, inv_mul_cancel₀ t0, one_smul]
    · rw [glue_gram, i', smul_smul, mul_inv_cancel₀ t0, one_smul]
    · rw [a1, b1, smul_add]
    · rw [i']; exact i
  obtain ⟨A, B, e1, e2, e3, e4, e5, e6⟩ := one h hz
  obtain ⟨A', B', f1, f2, f3, f4, f5, f6⟩ := one h' hz'
  have pdK := tight_pos hN (by linarith) δ0 h
  have pdK' := tight_pos hN (by linarith) δ0 h'
  -- the overlap of the larger frames
  have ov : (polarOf (glue p))ᵀ * polarOf (glue p') = (A * B⁻¹)ᵀ * R * (A' * B'⁻¹) + (N:ℝ)⁻¹ • ((B⁻¹)ᵀ * vecMulVec p.2 p'.2 * B'⁻¹) := by
    have g : (arr p.1)ᵀ * arr p'.1 = (t⁻¹ * t⁻¹) • (Aᵀ * R * A') := by
      conv_lhs => rw [polarOf_mul pdK, polarOf_mul pdK', e1, f1]
      rw [transpose_mul, transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hRd]
      simp only [Matrix.mul_assoc]
    have s : (t * t) * (t⁻¹ * t⁻¹) = 1 := by field_simp
    calc (polarOf (glue p))ᵀ * polarOf (glue p') = (t • B⁻¹)ᵀ * ((arr (glue p))ᵀ * arr (glue p')) * (t • B'⁻¹) := by
          rw [polarOf, polarOf, e2, f2, transpose_mul]; simp only [Matrix.mul_assoc]
      _ = (t * t) • ((B⁻¹)ᵀ * ((t⁻¹ * t⁻¹) • (Aᵀ * R * A') + vecMulVec p.2 p'.2) * B'⁻¹) := by
          rw [glue_mul, g, transpose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      _ = _ := by
          rw [Matrix.mul_add, Matrix.add_mul, smul_add, Matrix.mul_smul, Matrix.smul_mul, smul_smul, s, one_smul, tt, transpose_mul]
          simp only [Matrix.mul_assoc]
  have η4 : 2 * δ ≤ 1 / 4 := by linarith
  set x : ℝ := (N:ℝ)⁻¹ * c with hx
  have xδ : x ≤ 2 * δ := by rw [hx, inv_mul_le_iff₀ N0]; nlinarith
  have nX {q : r → ℝ} (hq : q ⬝ᵥ q ≤ c) : ‖(N:ℝ)⁻¹ • vecMulVec q q‖ ≤ x := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr N0.le)]
    exact mul_le_mul_of_nonneg_left (outer_norm hq hq) (inv_nonneg.mpr N0.le)
  have F := factor_near e3 e4 e5 e6 η4
  have F' := factor_near f3 f4 f5 f6 η4
  have δ8 : 0 ≤ 4 * (2 * δ) := by linarith
  have O := overlap_near (Rr := R) (F.trans (mul_le_mul_of_nonneg_left (nX hz) δ8)) (F'.trans (mul_le_mul_of_nonneg_left (nX hz') δ8)) (nX hz) (nX hz')
    (by rw [transpose_smul, outer_symm]) hR xδ η4
  have W := outer_near (inv_near e4 e6 η4).2 (inv_near f4 f6 η4).2 (outer_norm hz hz') η4
  set Z := vecMulVec p.2 p'.2 with hZ
  set P := A * B⁻¹
  set P' := A' * B'⁻¹
  have split : (N:ℝ) • ((polarOf (glue p))ᵀ * polarOf (glue p') - R) - (Z - (1 / 2 : ℝ) • (vecMulVec p.2 p.2 * R) - (1 / 2 : ℝ) • (R * vecMulVec p'.2 p'.2)) =
      (N:ℝ) • (Pᵀ * R * P' - (R - (1 / 2 : ℝ) • ((N:ℝ)⁻¹ • vecMulVec p.2 p.2 * R) - (1 / 2 : ℝ) • (R * ((N:ℝ)⁻¹ • vecMulVec p'.2 p'.2)))) + ((B⁻¹)ᵀ * Z * B'⁻¹ - Z) := by
    have k1 : (N:ℝ) • ((1 / 2 : ℝ) • ((N:ℝ)⁻¹ • vecMulVec p.2 p.2 * R)) = (1 / 2 : ℝ) • (vecMulVec p.2 p.2 * R) := by
      rw [Matrix.smul_mul, smul_smul, smul_smul]; congr 1; field_simp
    have k2 : (N:ℝ) • ((1 / 2 : ℝ) • (R * ((N:ℝ)⁻¹ • vecMulVec p'.2 p'.2))) = (1 / 2 : ℝ) • (R * vecMulVec p'.2 p'.2) := by
      rw [Matrix.mul_smul, smul_smul, smul_smul]; congr 1; field_simp
    have k3 : (N:ℝ) • ((N:ℝ)⁻¹ • ((B⁻¹)ᵀ * Z * B'⁻¹)) = (B⁻¹)ᵀ * Z * B'⁻¹ := by rw [smul_smul, mul_inv_cancel₀ N0.ne', one_smul]
    rw [ov, smul_sub, smul_add, k3, smul_sub, smul_sub, smul_sub, k1, k2]
    abel
  rw [split]
  refine (norm_add_le _ _).trans ((add_le_add ?_ W).trans (le_of_eq (show 42 * δ * c + 5 * (2 * δ) * c = _ by ring)))
  rw [norm_smul, Real.norm_of_nonneg N0.le]
  refine (mul_le_mul_of_nonneg_left O N0.le).trans (le_of_eq ?_)
  rw [hx]; field_simp; ring
end overlaps
end Projection.Gibbs
#print axioms Projection.Gibbs.glue_law
#print axioms Projection.Gibbs.larger_overlap
