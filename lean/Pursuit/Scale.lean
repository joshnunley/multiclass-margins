import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-! The cost of a frame does not increase when its path is scaled down.
The path has values `q j`, jumps `a j` and times `s j`. With
`E j = ∑ i, (if i ≤ j then 1 else 1 - s i) • a i` the resolvents are `(1 - t E j)⁻¹`. -/
open Matrix
open scoped MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Scale
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The two diagonal formulas behind the derivative in the scale. -/
theorem spectral {E : Matrix ι ι ℝ} (hE : E.IsHermitian) : ∃ (μ : ι → ℝ) (U : Matrix ι ι ℝ), Uᵀ * U = 1 ∧ U * Uᵀ = 1 ∧
    (∀ t : ℝ, 1 - t • E = U * diagonal (fun i => 1 - t * μ i) * Uᵀ) := by
  refine ⟨hE.eigenvalues, (hE.eigenvectorUnitary : Matrix ι ι ℝ), ?_, ?_, fun t => ?_⟩
  · have := (Matrix.mem_unitaryGroup_iff'.mp hE.eigenvectorUnitary.2)
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have := (Matrix.mem_unitaryGroup_iff.mp hE.eigenvectorUnitary.2)
    rwa [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at this
  · have h1 := (Matrix.mem_unitaryGroup_iff.mp hE.eigenvectorUnitary.2)
    rw [star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] at h1
    have h2 := hE.spectral_theorem
    have h3 : E = (hE.eigenvectorUnitary : Matrix ι ι ℝ) * diagonal hE.eigenvalues * (hE.eigenvectorUnitary : Matrix ι ι ℝ)ᵀ := by
      conv_lhs => rw [h2]
      rw [Unitary.conjStarAlgAut_apply, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial]
      rfl
    have h4 : diagonal (fun i => 1 - t * hE.eigenvalues i) = (1 : Matrix ι ι ℝ) - t • diagonal hE.eigenvalues := by
      ext i j; by_cases h : i = j <;> simp [h, diagonal, one_apply]
    rw [h4, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, h1, Matrix.mul_smul, Matrix.smul_mul, ← h3]

variable {E : Matrix ι ι ℝ} {μ : ι → ℝ} {U : Matrix ι ι ℝ}

theorem diag_det (h1 : Uᵀ * U = 1) (t : ℝ) :
    (U * diagonal (fun i => 1 - t * μ i) * Uᵀ).det = ∏ i, (1 - t * μ i) := by
  rw [det_mul, det_mul, det_diagonal, mul_right_comm, ← det_mul, ← det_mul_comm, h1, det_one, one_mul]

theorem diag_pos (h1 : Uᵀ * U = 1) {t : ℝ} (h : (U * diagonal (fun i => 1 - t * μ i) * Uᵀ).PosDef) (i : ι) :
    0 < 1 - t * μ i := by
  have h2 : Uᵀ * (U * diagonal (fun i => 1 - t * μ i) * Uᵀ) * U = diagonal fun i => 1 - t * μ i := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one]
  have hU : IsUnit U := (Matrix.isUnit_iff_isUnit_det _).mpr (by
    have := congrArg det h1
    rw [det_mul, det_transpose, det_one] at this
    exact IsUnit.of_mul_eq_one _ this)
  have h3 := h.conjTranspose_mul_mul_same (B := U) (Matrix.mulVec_injective_of_isUnit hU)
  rw [conjTranspose_eq_transpose_of_trivial, h2] at h3
  exact (posDef_diagonal_iff.mp h3) i

theorem diag_inv (h1 : Uᵀ * U = 1) (h2 : U * Uᵀ = 1) {t : ℝ} (hp : ∀ i, 0 < 1 - t * μ i) :
    (U * diagonal (fun i => 1 - t * μ i) * Uᵀ)⁻¹ = U * diagonal (fun i => (1 - t * μ i)⁻¹) * Uᵀ := by
  apply inv_eq_right_inv
  have h3 : diagonal (fun i => 1 - t * μ i) * diagonal (fun i => (1 - t * μ i)⁻¹) = (1 : Matrix ι ι ℝ) := by
    rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact mul_inv_cancel₀ (hp i).ne'
  calc _ = U * diagonal (fun i => 1 - t * μ i) * (Uᵀ * U) * diagonal (fun i => (1 - t * μ i)⁻¹) * Uᵀ := by
        simp only [Matrix.mul_assoc]
    _ = U * (diagonal (fun i => 1 - t * μ i) * diagonal (fun i => (1 - t * μ i)⁻¹)) * Uᵀ := by
        rw [h1, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = 1 := by rw [h3, Matrix.mul_one, h2]

/-- Derivative of the log determinant in the scale. -/
theorem logdet_deriv (hE : E.IsHermitian) {t : ℝ} (ht : t ≠ 0) (hp : (1 - t • E).PosDef) :
    HasDerivAt (fun x : ℝ => Real.log (1 - x • E).det) ((Fintype.card ι - ((1 - t • E)⁻¹).trace) / t) t := by
  obtain ⟨μ, U, h1, h2, h3⟩ := spectral hE
  rw [h3] at hp
  have hpos := diag_pos h1 hp
  have hf : (fun x : ℝ => Real.log (1 - x • E).det) =ᶠ[nhds t] fun x => ∑ i, Real.log (1 - x * μ i) := by
    have : ∀ᶠ x in nhds t, ∀ i, 0 < 1 - x * μ i := by
      rw [Filter.eventually_all]; intro i
      exact (Continuous.tendsto (by fun_prop : Continuous fun x : ℝ => 1 - x * μ i) t).eventually (lt_mem_nhds (hpos i))
    filter_upwards [this] with x hx
    rw [h3, diag_det h1, Real.log_prod fun i _ => (hx i).ne']
  refine HasDerivAt.congr_of_eventuallyEq ?_ hf
  have hd (i : ι) : HasDerivAt (fun x : ℝ => Real.log (1 - x * μ i)) ((1 - (1 - t * μ i)⁻¹) / t) t := by
    have h4 := (((hasDerivAt_id t).mul_const (μ i)).const_sub 1).log (hpos i).ne'
    refine h4.congr_deriv ?_
    have h5 := (hpos i).ne'
    simp only [id]
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - t * μ i := ⟨_, rfl⟩
    rw [← hw] at h5 ⊢
    have e : w⁻¹ * w = 1 := inv_mul_cancel₀ h5
    rw [div_eq_div_iff h5 ht]
    linear_combination e - hw
  refine (HasDerivAt.fun_sum fun i _ => hd i).congr_deriv ?_
  rw [h3, diag_inv h1 h2 hpos, trace_mul_cycle, h1, Matrix.one_mul, trace_diagonal, ← Finset.sum_div,
    Finset.sum_sub_distrib]
  simp

/-- Derivative of the root term in the scale. -/
theorem root_deriv (hE : E.IsHermitian) (A : Matrix ι ι ℝ) {t : ℝ} (hp : (1 - t • E).PosDef) :
    HasDerivAt (fun x : ℝ => x * ((1 - x • E)⁻¹ * A).trace) (((1 - t • E)⁻¹ * A * (1 - t • E)⁻¹).trace) t := by
  obtain ⟨μ, U, h1, h2, h3⟩ := spectral hE
  rw [h3] at hp
  have hpos := diag_pos h1 hp
  set α : ι → ℝ := fun i => (Uᵀ * A * U) i i with hα
  have e1 (g : ι → ℝ) : (U * diagonal g * Uᵀ * A).trace = ∑ i, g i * α i := by
    rw [Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc, trace_mul_comm]
    simp [trace, diagonal_mul, hα]
  have hf : (fun x : ℝ => x * ((1 - x • E)⁻¹ * A).trace) =ᶠ[nhds t] fun x => ∑ i, x * ((1 - x * μ i)⁻¹ * α i) := by
    have : ∀ᶠ x in nhds t, ∀ i, 0 < 1 - x * μ i := by
      rw [Filter.eventually_all]; intro i
      exact (Continuous.tendsto (by fun_prop : Continuous fun x : ℝ => 1 - x * μ i) t).eventually (lt_mem_nhds (hpos i))
    filter_upwards [this] with x hx
    rw [h3, diag_inv h1 h2 hx, e1, Finset.mul_sum]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hf
  have hd (i : ι) : HasDerivAt (fun x : ℝ => x * ((1 - x * μ i)⁻¹ * α i)) ((1 - t * μ i)⁻¹ * (1 - t * μ i)⁻¹ * α i) t := by
    have h4 := (hasDerivAt_id t).mul ((((hasDerivAt_id t).mul_const (μ i)).const_sub 1).inv (hpos i).ne' |>.mul_const (α i))
    refine h4.congr_deriv ?_
    have h5 := (hpos i).ne'
    simp only [id, Pi.inv_apply]
    obtain ⟨w, hw⟩ : ∃ w, w = 1 - t * μ i := ⟨_, rfl⟩
    rw [← hw] at h5 ⊢
    have e : w⁻¹ * w = 1 := inv_mul_cancel₀ h5
    linear_combination (-(α i) * w⁻¹) * e + (w⁻¹ ^ 2 * α i) * hw
  refine (HasDerivAt.fun_sum fun i _ => hd i).congr_deriv ?_
  rw [h3, diag_inv h1 h2 hpos, trace_mul_comm, ← Matrix.mul_assoc]
  have e2 : U * diagonal (fun i => (1 - t * μ i)⁻¹) * Uᵀ * (U * diagonal (fun i => (1 - t * μ i)⁻¹) * Uᵀ) =
      U * diagonal (fun i => (1 - t * μ i)⁻¹ * (1 - t * μ i)⁻¹) * Uᵀ := by
    calc _ = U * diagonal (fun i => (1 - t * μ i)⁻¹) * (Uᵀ * U) * diagonal (fun i => (1 - t * μ i)⁻¹) * Uᵀ := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [h1, Matrix.mul_one, Matrix.mul_assoc U, diagonal_mul_diagonal]
  rw [e2, e1]

/-- Order reversal of the inverse. -/
theorem inv_mono {X Y : Matrix ι ι ℝ} (hY : Y.PosDef) (h : Y ≤ X) : X⁻¹ ≤ Y⁻¹ := by
  have hd := Matrix.le_iff.mp h
  have hX : X.PosDef := by
    have := hY.add_posSemidef hd; rwa [add_sub_cancel] at this
  have x1 : X⁻¹ * X = 1 := nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit)
  have x2 : X * X⁻¹ = 1 := mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hX.isUnit)
  have y1 : Y⁻¹ * Y = 1 := nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit)
  have y2 : Y * Y⁻¹ = 1 := mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hY.isUnit)
  have hs := hX.inv.1.eq
  have a1 := hd.conjTranspose_mul_mul_same X⁻¹
  have a2 := hY.inv.posSemidef.conjTranspose_mul_mul_same ((X - Y) * X⁻¹)
  rw [conjTranspose_mul, hs, hd.1.eq] at a2
  rw [hs] at a1
  rw [Matrix.le_iff]
  have e : Y⁻¹ - X⁻¹ = X⁻¹ * (X - Y) * X⁻¹ + X⁻¹ * (X - Y) * Y⁻¹ * ((X - Y) * X⁻¹) := by
    have h1 : Y⁻¹ * ((X - Y) * X⁻¹) = Y⁻¹ - X⁻¹ := by
      rw [Matrix.sub_mul, x2, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, y1, Matrix.one_mul]
    have h2 : X⁻¹ * (X - Y) * Y⁻¹ = Y⁻¹ - X⁻¹ := by
      rw [Matrix.mul_sub, x1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, y2, Matrix.mul_one]
    rw [Matrix.mul_assoc _ Y⁻¹, h1, Matrix.mul_sub (X⁻¹ * (X - Y)) Y⁻¹ X⁻¹, h2]; abel
  rw [e]
  exact a1.add a2
/-- The sum of the paired prices is the derivative of the cost, up to the scale. -/
theorem pairing {l : ℕ} {s : ℕ → ℝ} {a C : ℕ → Matrix ι ι ℝ} (hs0 : s 0 = 0) (hs : ∀ j < l, s j ≤ s (j + 1))
    (hp : ∀ j < l, 0 < s (j + 1)) (hs1 : s l ≤ 1) (ha : ∀ j, (a j).PosSemidef)
    (hC : ∀ j ≤ l, (C j).PosDef) (hstep : ∀ j < l, C j - C (j + 1) = s (j + 1) • a (j + 1))
    (hend : C l + ∑ i ∈ Finset.range (l + 1), a i = 1) :
    0 ≤ ((C 0)⁻¹ * a 0 * (C 0)⁻¹).trace + (Fintype.card ι - ((C l)⁻¹).trace) +
      ∑ j ∈ Finset.range l, (((C (j + 1))⁻¹).trace - ((C j)⁻¹).trace) / s (j + 1) := by
  let D (j : ℕ) : Matrix ι ι ℝ := (C j)⁻¹
  let q (j : ℕ) : Matrix ι ι ℝ := ∑ i ∈ Finset.range (j + 1), a i
  let b (j : ℕ) : Matrix ι ι ℝ := D 0 * a 0 * D 0 + ∑ i ∈ Finset.range j, (s (i + 1))⁻¹ • (D (i + 1) - D i)
  have hDC (j) (hj : j ≤ l) : D j * C j = 1 := nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (hC j hj).isUnit)
  have hDpos (j) (hj : j ≤ l) : (D j).PosSemidef := (hC j hj).inv.posSemidef
  have hq (j) : (q j).PosSemidef := posSemidef_sum _ fun i _ => ha i
  have hb (j) (hj : j ≤ l) : (b j).PosSemidef := by
    refine PosSemidef.add ?_ (posSemidef_sum _ fun i hi => ?_)
    · have := (ha 0).conjTranspose_mul_mul_same (D 0)
      rwa [(hDpos 0 (Nat.zero_le _)).1.eq] at this
    · have hi' : i < l := (Finset.mem_range.mp hi).trans_le hj
      refine PosSemidef.smul ?_ (inv_nonneg.mpr (hp i hi').le)
      refine Matrix.le_iff.mp (inv_mono (hC (i + 1) hi') (Matrix.le_iff.mpr ?_))
      rw [hstep i hi']
      exact (ha _).smul (hp i hi').le
  have key : ∀ j ≤ l, ∑ i ∈ Finset.range j, (s (i + 1) - s i) • (b i * q i) =
      (s j • b j - D j) * q j + b j * C j := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [Finset.range_zero, Finset.sum_empty, hs0, zero_smul, zero_sub, b, q, add_zero, zero_add,
        Finset.range_one, Finset.sum_singleton]
      rw [Matrix.mul_assoc _ (D 0), hDC 0 (Nat.zero_le _), Matrix.mul_one, Matrix.neg_mul, neg_add_cancel]
    | succ j ih =>
      intro hj
      have hj' : j < l := hj
      rw [Finset.sum_range_succ, ih hj'.le]
      have e1 : q (j + 1) = q j + a (j + 1) := Finset.sum_range_succ _ _
      have e2 : b (j + 1) = b j + (s (j + 1))⁻¹ • (D (j + 1) - D j) := by
        simp only [b]; rw [Finset.sum_range_succ, add_assoc]
      have e3 : C j = C (j + 1) + s (j + 1) • a (j + 1) := by rw [← hstep j hj']; abel
      have hsj := (hp j hj').ne'
      have e4 : D (j + 1) * C (j + 1) = 1 := hDC _ hj
      have e5 : D j * C (j + 1) = 1 - s (j + 1) • (D j * a (j + 1)) := by
        have := hDC j hj'.le
        rw [e3, Matrix.mul_add, Matrix.mul_smul] at this
        rw [← this]; abel
      have e6 : (s (j + 1))⁻¹ • ((D (j + 1) - D j) * C (j + 1)) = D j * a (j + 1) := by
        rw [Matrix.sub_mul, e4, e5, sub_sub_cancel, smul_smul, inv_mul_cancel₀ hsj, one_smul]
      have e7 : s (j + 1) • b (j + 1) - D (j + 1) = s (j + 1) • b j - D j := by
        rw [e2, smul_add, smul_smul, mul_inv_cancel₀ hsj, one_smul]; abel
      have e8 : b (j + 1) * C (j + 1) = b j * C (j + 1) + D j * a (j + 1) := by
        rw [e2, Matrix.add_mul, Matrix.smul_mul, e6]
      rw [e7, e8, e1, e3, Matrix.mul_add, Matrix.mul_add, Matrix.mul_smul]
      simp only [Matrix.sub_mul, Matrix.smul_mul, sub_smul]
      abel
  have total : ∑ i ∈ Finset.range l, (s (i + 1) - s i) • (b i * q i) + (1 - s l) • (b l * q l) = b l - D l + 1 := by
    rw [key l le_rfl]
    have hql : q l = 1 - C l := by rw [← hend]; simp only [q]; abel
    simp only [hql, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_one, hDC l le_rfl]
    module
  have nn (j) (hj : j ≤ l) : 0 ≤ (b j * q j).trace := by
    have hR : CFC.sqrt (q j) * CFC.sqrt (q j) = q j :=
      CFC.sqrt_mul_sqrt_self _ (Matrix.nonneg_iff_posSemidef.mpr (hq j))
    have hs : (CFC.sqrt (q j)).IsHermitian := (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg (q j))).1
    rw [← hR, ← Matrix.mul_assoc, trace_mul_comm, ← Matrix.mul_assoc]
    have := (hb j hj).mul_mul_conjTranspose_same (CFC.sqrt (q j))
    rw [hs.eq] at this
    exact this.trace_nonneg
  have h1 := congrArg trace total
  rw [trace_add, trace_sum, trace_add, trace_sub, trace_one] at h1
  have h2 : 0 ≤ (b l - D l + 1 : Matrix ι ι ℝ).trace := by
    rw [trace_add, trace_sub, trace_one, ← h1]
    refine add_nonneg (Finset.sum_nonneg fun i hi => ?_) ?_
    · have hi' := Finset.mem_range.mp hi
      rw [trace_smul]
      exact mul_nonneg (by linarith [hs i hi']) (nn i hi'.le)
    · rw [trace_smul]; exact mul_nonneg (by linarith) (nn l le_rfl)
  have h3 : (b l).trace = (D 0 * a 0 * D 0).trace + ∑ j ∈ Finset.range l, ((D (j + 1)).trace - (D j).trace) / s (j + 1) := by
    simp only [b]
    rw [trace_add, trace_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [trace_smul, trace_sub, smul_eq_mul, div_eq_inv_mul]
  rw [trace_add, trace_sub, trace_one, h3] at h2
  linarith

/-- Data of a step path in resolvent form. -/
structure Steps (l : ℕ) (s : ℕ → ℝ) (a E : ℕ → Matrix ι ι ℝ) : Prop where
  zero : s 0 = 0
  mono : ∀ j < l, s j ≤ s (j + 1)
  pos : ∀ j < l, 0 < s (j + 1)
  one : s l ≤ 1
  psd : ∀ j, (a j).PosSemidef
  last : (1 - E l).PosDef
  step : ∀ j < l, E (j + 1) - E j = s (j + 1) • a (j + 1)
  total : E l = ∑ i ∈ Finset.range (l + 1), a i

variable {l : ℕ} {s : ℕ → ℝ} {a E : ℕ → Matrix ι ι ℝ}

theorem Steps.gap (h : Steps l s a E) : ∀ k ≤ l, (1 - E (l - k)).PosDef := by
  intro k
  induction k with
  | zero => intro _; simpa using h.last
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 := h.step (l - (k + 1)) (by omega)
    rw [show l - (k + 1) + 1 = l - k by omega] at h2
    have h3 : 1 - E (l - (k + 1)) = 1 - E (l - k) + s (l - k) • a (l - k) := by rw [← h2]; abel
    rw [h3]
    refine h1.add_posSemidef ((h.psd _).smul ?_)
    have := h.pos (l - (k + 1)) (by omega)
    rw [show l - (k + 1) + 1 = l - k by omega] at this
    exact this.le

theorem Steps.posDef (h : Steps l s a E) {j : ℕ} (hj : j ≤ l) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    (1 - t • E j).PosDef := by
  have h2 := h.gap (l - j) (by omega)
  rw [show l - (l - j) = j by omega] at h2
  have h3 : 1 - t • E j = t • (1 - E j) + (1 - t) • (1 : Matrix ι ι ℝ) := by module
  rw [h3]
  exact (h2.smul h0).add_posSemidef (PosSemidef.one.smul (by linarith))

theorem Steps.herm (h : Steps l s a E) {j : ℕ} (hj : j ≤ l) : (E j).IsHermitian := by
  have h2 := h.gap (l - j) (by omega)
  rw [show l - (l - j) = j by omega] at h2
  have := (isHermitian_one (α := ℝ) (n := ι)).sub h2.1
  rwa [sub_sub_cancel] at this

/-- Twice the cost of the path scaled by `t`. -/
def cost2 (l : ℕ) (s : ℕ → ℝ) (a E : ℕ → Matrix ι ι ℝ) (t : ℝ) : ℝ :=
  t * ((1 - t • E 0)⁻¹ * a 0).trace + Real.log (1 - t • E l).det +
    ∑ j ∈ Finset.range l, (Real.log (1 - t • E j).det - Real.log (1 - t • E (j + 1)).det) / s (j + 1)

theorem Steps.deriv (h : Steps l s a E) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) :
    ∃ c, 0 ≤ c ∧ HasDerivAt (cost2 l s a E) c t := by
  have hp (j) (hj : j ≤ l) := h.posDef hj h0 h1
  have pr := pairing (s := s) (a := fun j => t • a j) (C := fun j => 1 - t • E j) h.zero h.mono h.pos h.one
    (fun j => (h.psd j).smul h0.le) hp (fun j hj => by
      have := h.step j hj
      have e : (1 - t • E j) - (1 - t • E (j + 1)) = t • (E (j + 1) - E j) := by module
      rw [e, this, smul_comm]) (by rw [h.total, ← Finset.smul_sum]; abel)
  refine ⟨_, div_nonneg pr h0.le, ?_⟩
  have d1 := root_deriv (h.herm (Nat.zero_le l)) (a 0) (hp 0 (Nat.zero_le l))
  have d2 := logdet_deriv (h.herm le_rfl) h0.ne' (hp l le_rfl)
  have d3 : HasDerivAt (fun t : ℝ => ∑ j ∈ Finset.range l, (Real.log (1 - t • E j).det -
      Real.log (1 - t • E (j + 1)).det) / s (j + 1)) (∑ j ∈ Finset.range l,
        ((Fintype.card ι - ((1 - t • E j)⁻¹).trace) / t - (Fintype.card ι - ((1 - t • E (j + 1))⁻¹).trace) / t) /
          s (j + 1)) t := by
    refine HasDerivAt.fun_sum fun j hj => ?_
    have hj' := Finset.mem_range.mp hj
    exact ((logdet_deriv (h.herm hj'.le) h0.ne' (hp j hj'.le)).sub
      (logdet_deriv (h.herm hj') h0.ne' (hp (j + 1) hj'))).div_const _
  refine ((d1.add d2).add d3).congr_deriv ?_
  rw [add_div, add_div, Finset.sum_div, Matrix.mul_smul, Matrix.smul_mul, trace_smul, smul_eq_mul,
    mul_div_cancel_left₀ _ h0.ne']
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← sub_div, div_div, div_div, mul_comm t]
  congr 1; ring

/-- The cost does not increase when the path is scaled down. -/
theorem Steps.scale (h : Steps l s a E) {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1) : cost2 l s a E t ≤ cost2 l s a E 1 := by
  have hm : MonotoneOn (cost2 l s a E) (Set.Icc t 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t 1) (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · obtain ⟨c, _, hc⟩ := h.deriv (h0.trans_le hx.1) hx.2
      exact hc.continuousAt.continuousWithinAt
    · rw [interior_Icc] at hx
      obtain ⟨c, _, hc⟩ := h.deriv (h0.trans hx.1) hx.2.le
      exact hc.differentiableAt.differentiableWithinAt
    · rw [interior_Icc] at hx
      obtain ⟨c, h2, hc⟩ := h.deriv (h0.trans hx.1) hx.2.le
      rw [hc.deriv]; exact h2
  exact hm (Set.left_mem_Icc.mpr h1) (Set.right_mem_Icc.mpr h1) h1

end Projection.Scale
#print axioms Projection.Scale.logdet_deriv
#print axioms Projection.Scale.root_deriv
#print axioms Projection.Scale.pairing
#print axioms Projection.Scale.Steps.scale
