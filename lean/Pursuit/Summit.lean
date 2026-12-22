import Pursuit.CubeLow
import Pursuit.Hoist
import Pursuit.TreeSwap
import Pursuit.LargerLaw
/-! **The tree with a linear field on one new coordinate.** The coordinate is a Gaussian vector in a
cube. The mean of the value at the root is above the exact value without the cube, up to an error
that is small for a large cube, uniformly over the trees. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered
variable {r : Type} [Fintype r] [DecidableEq r] {k : ℕ}

open Classical in
/-- A vector in the cube. -/
def snug (R : ℝ) (z : r → ℝ) : r → ℝ := if z ∈ cube r R then z else 0

theorem snug_in {R : ℝ} {z : r → ℝ} (h : z ∈ cube r R) : snug R z = z := if_pos h

theorem snug_mem {R : ℝ} (R0 : 0 ≤ R) (z : r → ℝ) : snug R z ∈ cube r R := by
  unfold snug
  split_ifs with h
  · exact h
  · intro α; simpa using R0

theorem snug_meas (R : ℝ) (α : r) : Measurable fun z : r → ℝ => snug R z α := by
  have : Measurable (snug (r := r) R) := Measurable.ite (cube_meas R) measurable_id measurable_const
  exact (measurable_pi_apply α).comp this

/-- The law in the cube. -/
def boxed (r : Type) [Fintype r] (R : ℝ) : Measure (r → ℝ) := ProbabilityTheory.cond (gauss r) (cube r R)

/-- **The energy of the new coordinate.** -/
def lode (A : Fin (k + 1) → Mat r) (Q : Mat r) (R : ℝ) (q : (r → ℝ) × (Fin k → r → ℝ)) (z : r → ℝ) : ℝ := pair (beamer A (snug R z)) (Fin.cons q.1 q.2) - bilin (snug R z) Q (snug R z) / 2

/-- The field at a leaf. -/
def gust (A : Fin (k + 1) → Mat r) (q : (r → ℝ) × (Fin k → r → ℝ)) : r → ℝ := A 0 *ᵥ q.1 + ∑ j, A j.succ *ᵥ q.2 j

theorem beamer_pair (A : Fin (k + 1) → Mat r) (z : r → ℝ) (m : Coef r k) : pair (beamer A z) m = z ⬝ᵥ ∑ l, A l *ᵥ m l := by
  rw [dotProduct_sum, pair]
  refine Finset.sum_congr rfl fun l _ => ?_
  simp only [beamer, dotProduct, mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem bilin_dot (z : r → ℝ) (P : Mat r) (z' : r → ℝ) : bilin z P z' = z ⬝ᵥ (P *ᵥ z') := by
  simp only [bilin, dotProduct, mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem lode_in {A : Fin (k + 1) → Mat r} {Q : Mat r} {R : ℝ} (q : (r → ℝ) × (Fin k → r → ℝ)) {z : r → ℝ} (h : z ∈ cube r R) : lode A Q R q z = well Q (gust A q) z := by
  rw [lode, snug_in h, beamer_pair, bilin_dot, well, gust, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The rate of growth. -/
def lodeK (A : Fin (k + 1) → Mat r) (R : ℝ) : ℝ := R * ∑ l, size1 (A l)

theorem lodeK_nonneg (A : Fin (k + 1) → Mat r) {R : ℝ} (R0 : 0 ≤ R) : 0 ≤ lodeK A R := mul_nonneg R0 (Finset.sum_nonneg fun _ _ => size1_nonneg _)

theorem lode_load (A : Fin (k + 1) → Mat r) (Q : Mat r) {R : ℝ} (R0 : 0 ≤ R) : Load (fun x => lodeK A R * mass1 x) (fun y : r → ℝ => R ^ 2 * size1 Q + lodeK A R * mass1 y) (lode A Q R) where
  meas := by
    have a : Measurable fun z : r → ℝ => beamer A (snug R z) := measurable_pi_lambda _ fun _ => measurable_pi_lambda _ fun _ => Finset.measurable_fun_sum _ fun α _ => (snug_meas R α).mul_const _
    have c : Measurable fun q : ((r → ℝ) × (Fin k → r → ℝ)) × (r → ℝ) => ((Fin.cons q.1.1 q.1.2 : Coef r k), q.2) :=
      (cons_meas.comp (measurable_fst.fst.prodMk measurable_fst.snd)).prodMk measurable_snd
    have b := (pair_form a).comp c
    have d : Measurable fun z : r → ℝ => bilin (snug R z) Q (snug R z) := bilin_meas (P := fun _ => Q) (snug_meas R) (snug_meas R) fun _ _ => measurable_const
    exact b.sub ((d.comp measurable_snd).div_const 2)
  grow y x z := by
    have h1 : |pair (beamer A (snug R z)) (Fin.cons y x)| ≤ lodeK A R * ∑ l, mass1 ((Fin.cons y x : Coef r k) l) := by
      refine pair_bound (fun l β => ?_) _
      have s1 : ∑ α, |A l α β| ≤ size1 (A l) := Finset.sum_le_sum fun α _ => Finset.single_le_sum (f := fun β => |A l α β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β)
      have s2 : size1 (A l) ≤ ∑ l, size1 (A l) := Finset.single_le_sum (f := fun l => size1 (A l)) (fun _ _ => size1_nonneg _) (Finset.mem_univ l)
      calc |beamer A (snug R z) l β| ≤ ∑ α, |snug R z α * A l α β| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α, R * |A l α β| := Finset.sum_le_sum fun α _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (snug_mem R0 z α) (abs_nonneg _)
        _ = R * ∑ α, |A l α β| := (Finset.mul_sum _ _ _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_left (s1.trans s2) R0
    have h2 : |bilin (snug R z) Q (snug R z) / 2| ≤ R ^ 2 * size1 Q := by
      have := bilin_le (snug_mem R0 z) (snug_mem R0 z) Q
      rw [abs_div, abs_two]
      linarith [abs_nonneg (bilin (snug R z) Q (snug R z))]
    refine (abs_sub _ _).trans ((add_le_add h1 h2).trans (le_of_eq ?_))
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, ← Finset.mul_sum]
    ring

theorem boxed_prob {R : ℝ} (hp : gauss r (cube r R) ≠ 0) : IsProbabilityMeasure (boxed r R) := cond_isProbabilityMeasure hp

/-- The log integral at a leaf. -/
theorem lode_pool (A : Fin (k + 1) → Mat r) (Q : Mat r) {R : ℝ} (hp : gauss r (cube r R) ≠ 0) (q : (r → ℝ) × (Fin k → r → ℝ)) (pos : 0 < ∫ z in cube r R, Real.exp (well Q (gust A q) z) ∂gauss r) :
    Real.log (∫ z in cube r R, Real.exp (well Q (gust A q) z) ∂gauss r) ≤ pool (boxed r R) (lode A Q R) q := by
  have e : ∫ z, Real.exp (lode A Q R q z) ∂boxed r R = (gauss r (cube r R))⁻¹.toReal * ∫ z in cube r R, Real.exp (well Q (gust A q) z) ∂gauss r := by
    rw [boxed, ProbabilityTheory.cond, integral_smul_measure, smul_eq_mul]
    congr 1
    exact setIntegral_congr_fun (cube_meas R) fun z hz => by simp only [lode_in q hz]
  have one : 1 ≤ (gauss r (cube r R))⁻¹.toReal := by
    rw [ENNReal.toReal_inv]
    exact (one_le_inv₀ (ENNReal.toReal_pos hp (measure_ne_top _ _))).mpr (ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one))
  rw [pool, e]
  exact Real.log_le_log pos (le_mul_of_one_le_left pos.le one)

section norms
/-- A positive matrix is bounded by its trace. -/
theorem outer_trace_le (A : Mat r) : ‖A * Aᵀ‖ ≤ (A * Aᵀ).trace := by
  have t0 : 0 ≤ (Aᵀ * A).trace := by
    rw [trace]
    refine Finset.sum_nonneg fun α _ => ?_
    rw [diag_apply, mul_apply]
    exact Finset.sum_nonneg fun β _ => mul_self_nonneg _
  have h := norm_frob (Real.sqrt_nonneg _) (le_of_eq (Real.sq_sqrt t0).symm)
  have n : ‖Aᵀ‖ = ‖A‖ := by rw [← conjTranspose_eq_transpose_of_trivial]; exact l2_opNorm_conjTranspose A
  calc ‖A * Aᵀ‖ ≤ ‖A‖ * ‖Aᵀ‖ := norm_mul_le _ _
    _ ≤ √(Aᵀ * A).trace * √(Aᵀ * A).trace := by rw [n]; exact mul_le_mul h h (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.mul_self_sqrt t0, trace_mul_comm]

/-- The mean of the exponentials of the coordinates of a Gaussian vector. -/
theorem burst_mean (E A : Mat r) (hE : Eᵀ = E) {g v : ℝ} (hg : ‖E‖ ≤ g) (hv : (A * Aᵀ).trace ≤ v) (t : ℝ) :
    Integrable (fun y : r → ℝ => burst t (E *ᵥ (A *ᵥ y))) (gauss r) ∧ ∫ y, burst t (E *ᵥ (A *ᵥ y)) ∂gauss r ≤ 2 * Fintype.card r * Real.exp (t ^ 2 / 2 * (g ^ 2 * v)) := by
  have g0 : 0 ≤ g := (norm_nonneg _).trans hg
  have o (t' : ℝ) (ht : t' ^ 2 = t ^ 2) (β : r) : Integrable (fun y : r → ℝ => Real.exp (t' * (E *ᵥ (A *ᵥ y)) β)) (gauss r) ∧ ∫ y, Real.exp (t' * (E *ᵥ (A *ᵥ y)) β) ∂gauss r ≤ Real.exp (t ^ 2 / 2 * (g ^ 2 * v)) := by
    let p : r → ℝ := t' • (E * A) β
    obtain ⟨i, e⟩ := gauss_one (PosDef.one (n := r) (R := ℝ)) p
    have q (z : r → ℝ) : (z ⬝ᵥ z - z ⬝ᵥ ((1 : Mat r) *ᵥ z)) / 2 + z ⬝ᵥ p = t' * (E *ᵥ (A *ᵥ z)) β := by
      rw [one_mulVec, sub_self, zero_div, zero_add, mulVec_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_comm]; rfl
    simp only [q] at i e
    refine ⟨i, ?_⟩
    rw [e]
    refine Real.exp_le_exp.mpr ?_
    have d : p ⬝ᵥ ((1 : Mat r)⁻¹ *ᵥ p) = t ^ 2 * (E * (A * Aᵀ) * E) β β := by
      rw [inv_one, one_mulVec, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, ht]
      congr 1
      have : E * (A * Aᵀ) * E = (E * A) * (E * A)ᵀ := by rw [transpose_mul, hE]; simp only [Matrix.mul_assoc]
      rw [this, mul_apply]; rfl
    rw [d, det_one, Real.log_one, zero_div, sub_zero]
    have b : (E * (A * Aᵀ) * E) β β ≤ g ^ 2 * v := by
      refine (le_abs_self _).trans ((entry_le _ β β).trans ((norm_mul_le _ _).trans ?_))
      have n1 : ‖E * (A * Aᵀ)‖ ≤ g * v := (norm_mul_le _ _).trans (mul_le_mul hg ((outer_trace_le A).trans hv) (norm_nonneg _) g0)
      calc ‖E * (A * Aᵀ)‖ * ‖E‖ ≤ (g * v) * g := mul_le_mul n1 hg (norm_nonneg _) ((norm_nonneg _).trans n1)
        _ = _ := by ring
    nlinarith [mul_le_mul_of_nonneg_left b (sq_nonneg t)]
  have i1 (β : r) : Integrable (fun y : r → ℝ => Real.exp (t * (E *ᵥ (A *ᵥ y)) β) + Real.exp (-t * (E *ᵥ (A *ᵥ y)) β)) (gauss r) := (o t rfl β).1.add (o (-t) (neg_sq t) β).1
  refine ⟨integrable_finsetSum _ fun β _ => i1 β, ?_⟩
  simp only [burst]
  rw [integral_finsetSum _ fun β _ => i1 β]
  refine (Finset.sum_le_sum (g := fun _ => 2 * Real.exp (t ^ 2 / 2 * (g ^ 2 * v))) fun β _ => ?_).trans (le_of_eq ?_)
  · rw [integral_add (o t rfl β).1 (o (-t) (neg_sq t) β).1, two_mul]
    exact add_le_add (o t rfl β).2 (o (-t) (neg_sq t) β).2
  · rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
end norms

/-- **The mean value at the root.** -/
theorem summit_low [Nonempty r] {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (A : Fin (k + 1) → Mat r) {Q : Mat r} {D : Fin (k + 1) → Mat r} (h0 : (D 0).PosDef)
    (st : ∀ i : Fin k, D i.succ = D i.castSucc + s i • (A i.succ * (A i.succ)ᵀ)) (top : D (Fin.last k) = 1 + Q) {g v : ℝ} (hg : ∀ i, ‖(D i)⁻¹‖ ≤ g) (hv : ∑ l, (A l * (A l)ᵀ).trace ≤ v)
    {d₀ d₂ q R : ℝ} (hR : 1 ≤ R) (e0 : |Real.log (1 + Q).det| ≤ d₀) (e2 : ∀ x : r → ℝ, x ⬝ᵥ ((1 + Q) *ᵥ x) ≤ d₂ * ∑ β, x β ^ 2) (d0 : 0 ≤ d₂) (q0 : 0 ≤ q)
    (hq : ∀ z ∈ cube r 1, z ⬝ᵥ (Q *ᵥ z) ≤ q) (hp : 0 < (gauss r).real (cube r 1)) :
    -Real.log (1 + Q).det / 2 + (∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i) / 2 + ((D 0)⁻¹ * (A 0 * (A 0)ᵀ)).trace / 2 -
        (Real.exp (g / 2) * (2 + 4 * Fintype.card r * (d₀ + d₂ + q - Real.log ((gauss r).real (cube r 1))))) * Real.exp (-R) * (2 * Fintype.card r * Real.exp (2 * (g ^ 2 * v))) ≤
      ∫ y, root (gauss r) s (boxed r R) (lode A Q R) y ∂gauss r := by
  have R0 : 0 ≤ R := by linarith
  have pdD (i) : (D i).PosDef := steps_pos (A := fun i => A i.succ) hs h0 st i
  have hQ : (1 + Q).PosDef := top ▸ pdD _
  have g0 : 0 ≤ g := (norm_nonneg _).trans (hg 0)
  have cp : gauss r (cube r R) ≠ 0 := by
    have sub : cube r 1 ⊆ cube r R := fun z hz α => (hz α).trans hR
    have : gauss r (cube r 1) ≠ 0 := fun h => by simp [Measure.real, h] at hp
    exact fun h => this (measure_mono_null sub h)
  have pr := boxed_prob cp
  have ld := lode_load A Q R0
  have li := mass1_light (ι := r) (lodeK_nonneg A R0)
  have m : MeasurePreserving (fun y : Unit × r → ℝ => fun β => y ((), β)) (gauss (Unit × r)) (gauss r) := draw_sub (μ := gaussianReal 0 1) fun a b e => by simpa using e
  set Λ : ℝ := Real.exp (g / 2) * (2 + 4 * Fintype.card r * (d₀ + d₂ + q - Real.log ((gauss r).real (cube r 1)))) with hΛ
  have Λ0 : 0 ≤ Λ := by
    have : Real.log ((gauss r).real (cube r 1)) ≤ 0 := Real.log_nonpos hp.le measureReal_le_one
    have : 0 ≤ d₀ := (abs_nonneg _).trans e0
    have : 0 ≤ d₀ + d₂ + q - Real.log ((gauss r).real (cube r 1)) := by linarith
    positivity
  have c0 : 0 ≤ Λ * Real.exp (-R) := mul_nonneg Λ0 (Real.exp_pos _).le
  -- the bound at the leaves
  have leaf (p : (r → ℝ) × (Fin k → r → ℝ)) : crest Q (gust A p) - Λ * Real.exp (-R) * burst 2 ((1 + Q)⁻¹ *ᵥ gust A p) ≤ pool (boxed r R) (lode A Q R) p := by
    have h1 (β : r) : (1 + Q)⁻¹ β β ≤ g := by rw [← top]; exact (le_abs_self _).trans ((entry_le _ β β).trans (hg _))
    refine (cube_low hQ hR e0 h1 e2 d0 q0 hq hp (gust A p)).trans (lode_pool A Q cp p ?_)
    exact (mul_pos (Real.exp_pos _) hp).trans_le (cube_floor _ hR hq)
  let e : Fin k → ℝ := fun i => g ^ 2 * (A i.succ * (A i.succ)ᵀ).trace
  have tr0 (l : Fin (k + 1)) : 0 ≤ (A l * (A l)ᵀ).trace := (norm_nonneg (A l * (A l)ᵀ)).trans (outer_trace_le (A l))
  have he (i : Fin k) (β : r) : (D i.castSucc)⁻¹ β β - (D i.succ)⁻¹ β β ≤ s i * e i := by
    have u1 : IsUnit (D i.castSucc).det := isUnit_iff_ne_zero.mpr (pdD _).det_pos.ne'
    have u2 : IsUnit (D i.succ).det := isUnit_iff_ne_zero.mpr (pdD _).det_pos.ne'
    have d : (D i.castSucc)⁻¹ - (D i.succ)⁻¹ = s i • ((D i.castSucc)⁻¹ * (A i.succ * (A i.succ)ᵀ) * (D i.succ)⁻¹) := by
      have x : s i • (A i.succ * (A i.succ)ᵀ) = D i.succ - D i.castSucc := by rw [st i]; abel
      rw [← Matrix.smul_mul, ← Matrix.mul_smul, x, Matrix.mul_sub, Matrix.sub_mul, nonsing_inv_mul _ u1, Matrix.one_mul, Matrix.mul_assoc, mul_nonsing_inv _ u2, Matrix.mul_one]
    have d' := congrFun (congrFun d β) β
    rw [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at d'
    rw [d']
    refine mul_le_mul_of_nonneg_left ((le_abs_self _).trans ((entry_le _ β β).trans ((norm_mul_le _ _).trans ?_))) (hs i).le
    have n1 : ‖(D i.castSucc)⁻¹ * (A i.succ * (A i.succ)ᵀ)‖ ≤ g * (A i.succ * (A i.succ)ᵀ).trace := (norm_mul_le _ _).trans (mul_le_mul (hg _) (outer_trace_le _) (norm_nonneg _) g0)
    calc _ ≤ (g * (A i.succ * (A i.succ)ᵀ).trace) * g := mul_le_mul n1 (hg _) (norm_nonneg _) (mul_nonneg g0 (tr0 _))
      _ = _ := by simp only [e]; ring
  -- the recursion, with the marks as an array with one row
  let H' : (Unit × r → ℝ) × (Fin k → Unit × r → ℝ) → (r → ℝ) → ℝ := fun z u => lode A Q R (fun β => z.1 ((), β), fun i β => z.2 i ((), β)) u
  have ld' : Load (fun x : Unit × r → ℝ => lodeK A R * mass1 fun β => x ((), β)) (fun y : Unit × r → ℝ => R ^ 2 * size1 Q + lodeK A R * mass1 fun β => y ((), β)) H' := by
    have mm : Measurable fun q : ((Unit × r → ℝ) × (Fin k → Unit × r → ℝ)) × (r → ℝ) => (((fun β => q.1.1 ((), β)), fun i β => q.1.2 i ((), β)), q.2) :=
      ((measurable_pi_lambda _ fun β => (measurable_pi_apply ((), β)).comp measurable_fst.fst).prodMk
        (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun β => (measurable_pi_apply ((), β)).comp ((measurable_pi_apply i).comp measurable_fst.snd))).prodMk measurable_snd
    have h := ld.meas.comp mm
    exact ⟨h, fun p x u => ld.grow (fun β => p ((), β)) (fun i β => x i ((), β)) u⟩
  have li' : Light (gauss (Unit × r)) fun x : Unit × r → ℝ => lodeK A R * mass1 fun β => x ((), β) := li.comp m
  have sw (y : Unit × r → ℝ) : root (gauss (Unit × r)) s (boxed r R) H' y = root (gauss r) s (boxed r R) (lode A Q R) fun β => y ((), β) :=
    root_swap m m (MeasurePreserving.id _) ld (fun _ _ => rfl) li hs y
  have rm := root_int (ρ := boxed r R) (σ := gauss r) li hs ld ((integrable_const _).add (mass1_int.const_mul _))
  have mean : ∫ y, root (gauss r) s (boxed r R) (lode A Q R) y ∂gauss r = ∫ y, root (gauss (Unit × r)) s (boxed r R) H' y ∂gauss (Unit × r) := by
    have j := integral_map (μ := gauss (Unit × r)) m.measurable.aemeasurable (by rw [m.map_eq]; exact rm.aestronglyMeasurable)
    rw [m.map_eq] at j
    rw [j]
    exact integral_congr_ae (Eventually.of_forall fun y => (sw y).symm)
  have low (y : Unit × r → ℝ) := value_quad_ge li' 2 k s hs D (fun i => A i.succ) h0 st e he (ld'.tame (ρ := boxed r R)) (fun y i => A 0 *ᵥ line y i) (-Real.log (1 + Q).det / 2) (Λ * Real.exp (-R)) c0
    (fun y x => by
      refine le_trans (le_of_eq ?_) (leaf (fun β => y ((), β), fun i β => x i ((), β)))
      rw [top]
      simp only [frm, bump, burst, crest, gust, Finset.univ_unique, Finset.sum_singleton]
      rw [neg_div, neg_add_eq_sub]
      rfl) y
  obtain ⟨i1, v1⟩ := frm_mean (n := Unit) (D 0)⁻¹ (A 0)
  have Es : ((D 0)⁻¹)ᵀ = (D 0)⁻¹ := by
    have := h0.inv.isHermitian.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  obtain ⟨b1, b2⟩ := burst_mean (D 0)⁻¹ (A 0) Es (hg 0) (le_refl _) 2
  have b3 : Integrable (fun y : Unit × r → ℝ => bump 2 (D 0)⁻¹ fun i => A 0 *ᵥ line y i) (gauss (Unit × r)) := by
    have := m.integrable_comp_of_integrable b1
    refine this.congr (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_def, bump, burst, Finset.univ_unique, Finset.sum_singleton]
    rfl
  have b4 : ∫ y : Unit × r → ℝ, bump 2 (D 0)⁻¹ (fun i => A 0 *ᵥ line y i) ∂gauss (Unit × r) = ∫ y, burst 2 ((D 0)⁻¹ *ᵥ (A 0 *ᵥ y)) ∂gauss r := by
    have j := integral_map (μ := gauss (Unit × r)) m.measurable.aemeasurable (by rw [m.map_eq]; exact b1.aestronglyMeasurable)
    rw [m.map_eq] at j
    rw [j]
    refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    simp only [bump, burst, Finset.univ_unique, Finset.sum_singleton]
    rfl
  set c1 : ℝ := -Real.log (1 + Q).det / 2 + Fintype.card Unit / 2 * ∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i with hc1
  set c2 : ℝ := Λ * Real.exp (-R) * Real.exp (2 ^ 2 / 2 * ∑ i, e i) with hc2
  have c20 : 0 ≤ c2 := mul_nonneg c0 (Real.exp_pos _).le
  have i2 : Integrable (fun y : Unit × r → ℝ => c1 + frm (D 0)⁻¹ (fun i => A 0 *ᵥ line y i) / 2) (gauss (Unit × r)) := (integrable_const _).add (i1.div_const 2)
  have rm' : Integrable (root (gauss (Unit × r)) s (boxed r R) H') (gauss (Unit × r)) := by
    have := m.integrable_comp_of_integrable rm
    exact this.congr (Eventually.of_forall fun y => (sw y).symm)
  have fin := integral_mono (i2.sub (b3.const_mul c2)) rm' low
  rw [mean]
  refine le_trans ?_ fin
  change _ ≤ ∫ y : Unit × r → ℝ, (c1 + frm (D 0)⁻¹ (fun i => A 0 *ᵥ line y i) / 2 - c2 * bump 2 (D 0)⁻¹ fun i => A 0 *ᵥ line y i) ∂gauss (Unit × r)
  have s1 : ∫ y : Unit × r → ℝ, (c1 + frm (D 0)⁻¹ (fun i => A 0 *ᵥ line y i) / 2 - c2 * bump 2 (D 0)⁻¹ fun i => A 0 *ᵥ line y i) ∂gauss (Unit × r) =
      c1 + ((D 0)⁻¹ * (A 0 * (A 0)ᵀ)).trace / 2 - c2 * ∫ y, burst 2 ((D 0)⁻¹ *ᵥ (A 0 *ᵥ y)) ∂gauss r := by
    rw [integral_sub i2 (b3.const_mul c2), integral_add (integrable_const _) (i1.div_const 2), integral_const, probReal_univ, one_smul, integral_div, v1, integral_const_mul, b4]
    simp
  rw [s1, hc1]
  have s2 : c2 * ∫ y, burst 2 ((D 0)⁻¹ *ᵥ (A 0 *ᵥ y)) ∂gauss r ≤ Λ * Real.exp (-R) * (2 * Fintype.card r * Real.exp (2 * (g ^ 2 * v))) := by
    refine (mul_le_mul_of_nonneg_left b2 c20).trans ?_
    rw [hc2, mul_assoc (Λ * Real.exp (-R))]
    refine mul_le_mul_of_nonneg_left ?_ c0
    have x : Real.exp (2 ^ 2 / 2 * ∑ i, e i) * (2 * Fintype.card r * Real.exp (2 ^ 2 / 2 * (g ^ 2 * (A 0 * (A 0)ᵀ).trace))) = 2 * Fintype.card r * Real.exp (2 * (g ^ 2 * ∑ l, (A l * (A l)ᵀ).trace)) := by
      rw [mul_left_comm, ← Real.exp_add, Fin.sum_univ_succ]
      congr 2
      simp only [e, ← Finset.mul_sum]; ring
    rw [x]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv (sq_nonneg _)) (by norm_num)
  have s3 : (Fintype.card Unit : ℝ) / 2 * ∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i = (∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i) / 2 := by
    rw [Fintype.card_unit, Nat.cast_one]; ring
  rw [s3]
  linarith
end Projection.Gibbs
#print axioms Projection.Gibbs.summit_low
