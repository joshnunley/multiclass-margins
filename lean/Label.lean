import Halt
import Kernel
import Simplex
import Value
import Pursuit.Costform
import Pursuit.Flat
/-! The normalized cost of a margin, and the two threshold formulas as ordered extrema. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- The labels as orthonormal points. -/
def tag (i : Fin (r + 1)) : Ev (r + 1) := EuclideanSpace.single i 1

theorem tag_inj : Function.Injective (tag (r := r)) := fun i j h => by
  by_contra hij
  have := congrArg (fun x : Ev (r + 1) => x i) h
  simp [tag, hij] at this

open Classical in
/-- The label of a point. -/
def lab (x : Ev (r + 1)) : Fin (r + 1) := if h : ∃ i, x = tag i then h.choose else 0

theorem lab_tag (i : Fin (r + 1)) : lab (tag i) = i := by
  have h : ∃ j, tag i = tag j := ⟨i, rfl⟩
  rw [lab, dif_pos h]; exact (tag_inj h.choose_spec).symm

theorem lab_meas : Measurable (lab (r := r)) := by
  have h (i : Fin (r + 1)) (hi : i ≠ 0) : lab ⁻¹' {i} = {tag i} := by
    ext x
    simp only [mem_preimage, mem_singleton_iff]
    refine ⟨fun hx => ?_, fun hx => by rw [hx, lab_tag]⟩
    by_cases h : ∃ j, x = tag j
    · obtain ⟨j, rfl⟩ := h; rw [lab_tag] at hx; rw [hx]
    · rw [lab, dif_neg h] at hx; exact absurd hx.symm hi
  refine measurable_to_countable' fun i => ?_
  by_cases hi : i = 0
  · subst hi
    have e : lab ⁻¹' {(0 : Fin (r + 1))} = (⋃ i ∈ (Finset.univ.erase (0 : Fin (r + 1))), lab ⁻¹' {i})ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_iUnion, Finset.mem_erase, Finset.mem_univ, and_true, not_exists]
      exact ⟨fun h i hi h2 => hi (h2.symm.trans h), fun h => by_contra fun h2 => h _ h2 rfl⟩
    rw [e]
    refine (Finset.measurableSet_biUnion _ fun i hi => ?_).compl
    rw [h i (Finset.ne_of_mem_erase hi)]; exact measurableSet_singleton _
  · rw [h i hi]; exact measurableSet_singleton _

/-- The uniform law of the labels. -/
def coin (r : ℕ) : Measure (Ev (r + 1)) := ((r:ℝ≥0∞) + 1)⁻¹ • ∑ i, Measure.dirac (tag i)

instance : IsProbabilityMeasure (coin r) := ⟨by
  rw [coin, Measure.smul_apply, Measure.finsetSum_apply]
  simp only [measure_univ, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, smul_eq_mul]
  push_cast
  exact ENNReal.inv_mul_cancel (by simp) (by finiteness)⟩

theorem coin_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (f : Ev (r + 1) → F) :
    Integrable f (coin r) ∧ ∫ x, f x ∂(coin r) = ((r:ℝ) + 1)⁻¹ • ∑ i, f (tag i) := by
  have h (i : Fin (r + 1)) : Integrable f (Measure.dirac (tag i)) := integrable_dirac (by simp)
  refine ⟨(integrable_finsetSum_measure.mpr fun i _ => h i).smul_measure (by simp), ?_⟩
  rw [coin, integral_smul_measure, integral_finsetSum_measure fun i _ => h i]
  simp only [integral_dirac]
  congr 1
  rw [ENNReal.toReal_inv]; norm_cast

theorem lab_ae {p : Ev (r + 1) → Prop} (h : ∀ i, p (tag i)) : ∀ᵐ x ∂(coin r), p x := by
  simp [ae_iff, coin, Measure.finsetSum_apply, Measure.dirac_apply, h]

/-- The displacement to the nearest point, as a function of the mark. -/
def move (Δ : Simplex r) (t : ℝ) (p : Ev (r + 1) × Ev r) : Ev r := Δ.push t (lab p.1) p.2

theorem label_meas {F : Type*} [MeasurableSpace F] {f : Fin (r + 1) → Ev r → F} (h : ∀ l, Measurable (f l)) :
    Measurable fun p : Ev (r + 1) × Ev r => f (lab p.1) p.2 := by
  have h1 : Measurable fun p : Fin (r + 1) × Ev r => f p.1 p.2 := measurable_from_prod_countable_right h
  exact h1.comp ((lab_meas.comp measurable_fst).prodMk measurable_snd)

theorem move_meas (Δ : Simplex r) (t : ℝ) : Measurable (move Δ t) := label_meas fun _ => Δ.push_cont.measurable

theorem push_size (Δ : Simplex r) (t : ℝ) (l : Fin (r + 1)) (z : Ev r) : ‖Δ.push t l z‖ ≤ ‖z‖ + |t| := by
  have h := Δ.push_least (Δ.apex_mem l t) z
  have h1 : ‖Δ.push t l z‖ ≤ ‖t • Δ.v l - z‖ := by
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [sq_nonneg ‖t • Δ.v l - Δ.near t l z‖]
  refine h1.trans ((norm_sub_le _ _).trans ?_)
  rw [norm_smul, Real.norm_eq_abs, add_comm]
  exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg t) (Δ.vertex_le l))

theorem push_dist (Δ : Simplex r) (t : ℝ) (l : Fin (r + 1)) (z : Ev r) : Metric.infDist z (Δ.cone l t) = ‖Δ.push t l z‖ := by
  refine le_antisymm ((Metric.infDist_le_dist_of_mem (Δ.near_mem z)).trans_eq ?_) ?_
  · rw [dist_comm, dist_eq_norm, Simplex.near]; congr 1; abel
  · refine (Metric.le_infDist ⟨_, Δ.near_mem z⟩).mpr fun y hy => ?_
    rw [dist_comm, dist_eq_norm]
    refine le_of_sq_le_sq ?_ (norm_nonneg _)
    nlinarith [Δ.push_least hy z, sq_nonneg ‖y - Δ.near t l z‖]

/-- The normalized mean squared distance `c(t)`. -/
def base (Δ : Simplex r) (t : ℝ) : ℝ := (r:ℝ)⁻¹ * (((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, Metric.infDist z (Δ.cone l t) ^ 2 ∂(stdGaussian (Ev r)))

theorem gau_one : gau (1 : Mt r) = stdGaussian (Ev r) := multivariateGaussian_zero_one

variable {C : Clock r} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Flow C (coin r) μ) (P : Price r) (Δ : Simplex r)

theorem mark_meas' : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl

/-- The label and the Gaussian increments are independent. -/
theorem mark_last (hC : C.S 0 = 0) : μ.map (fun ω => (Y.mark ω, Y.B 1 ω)) = (coin r).prod (stdGaussian (Ev r)) := by
  have hd := (B_meas Y zero_le_one le_rfl).sub (B_meas Y le_rfl zero_le_one)
  have h1 := law_prod (Y.F.le 0) Y.mark_meas hd (Y.indep 0 1 le_rfl zero_le_one le_rfl)
  rw [Y.mark_law, Y.law 0 1 le_rfl zero_le_one le_rfl, hC, C.last, sub_zero, gau_one] at h1
  rw [← h1]
  refine Measure.map_congr ?_
  filter_upwards [start_ae Y hC] with ω h
  rw [Pi.sub_apply, h, sub_zero]

/-- Averages over a label and a Gaussian vector. -/
theorem mean_last (hC : C.S 0 = 0) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] [MeasurableSpace F] [BorelSpace F]
    [SecondCountableTopology F] {f : Fin (r + 1) → Ev r → F} (hf : ∀ l, Measurable (f l)) (hi : ∀ l, Integrable (f l) (stdGaussian (Ev r))) :
    Integrable (fun ω => f (lab (Y.mark ω)) (Y.B 1 ω)) μ ∧
    ∫ ω, f (lab (Y.mark ω)) (Y.B 1 ω) ∂μ = ((r:ℝ) + 1)⁻¹ • ∑ l, ∫ z, f l z ∂(stdGaussian (Ev r)) := by
  have hm := (mark_meas' Y).prodMk (B_meas Y zero_le_one le_rfl)
  have h1 := label_meas hf
  have h2 : Integrable (fun p : Ev (r + 1) × Ev r => f (lab p.1) p.2) ((coin r).prod (stdGaussian (Ev r))) := by
    rw [integrable_prod_iff h1.aestronglyMeasurable]
    exact ⟨Eventually.of_forall fun x => hi (lab x), (coin_int _).1⟩
  have h3 := mark_last Y hC
  refine ⟨by rw [← h3] at h2; exact h2.comp_measurable hm, ?_⟩
  rw [← integral_map hm.aemeasurable (f := fun p : Ev (r + 1) × Ev r => f (lab p.1) p.2) (by rw [h3]; exact h1.aestronglyMeasurable), h3,
    integral_prod _ h2, (coin_int _).2]
  simp_rw [lab_tag]

theorem norm_int_sq (Δ : Simplex r) (t : ℝ) (l : Fin (r + 1)) : Integrable (fun z => ‖Δ.push t l z‖ ^ 2) (stdGaussian (Ev r)) := by
  have h : MemLp (fun z : Ev r => ‖z‖ + |t|) 2 (stdGaussian (Ev r)) := (IsGaussian.memLp_two_id (μ := stdGaussian (Ev r))).norm.add (memLp_const _)
  refine MemLp.integrable_norm_pow' (p := 2) (h.mono Δ.push_cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_))
  exact (push_size Δ t l z).trans (le_abs_self _)

theorem base_eq (Δ : Simplex r) (t : ℝ) : base Δ t = (r:ℝ)⁻¹ * (((r:ℝ) + 1)⁻¹ * ∑ l, ∫ z, ‖Δ.push t l z‖ ^ 2 ∂(stdGaussian (Ev r))) := by
  simp only [base, push_dist]

/-- A displacement that makes every row meet the margin. -/
def Meets (t : ℝ) (D : Ω → Ev r) : Prop :=
  Measurable[Y.F 1] D ∧ MemLp D 2 μ ∧ ∀ᵐ ω ∂μ, Y.B 1 ω + D ω ∈ Δ.cone (lab (Y.mark ω)) t

theorem meets_move (t : ℝ) : Meets Y Δ t fun ω => move Δ t (Y.mark ω, Y.B 1 ω) := by
  have h1 : Measurable[Y.F 1] fun ω => move Δ t (Y.mark ω, Y.B 1 ω) :=
    (move_meas Δ t).comp ((Y.mark_meas.mono (Y.F.mono zero_le_one) le_rfl).prodMk (Y.adapted 1 zero_le_one le_rfl))
  refine ⟨h1, ?_, Eventually.of_forall fun ω => Δ.near_mem _⟩
  refine ((B_L Y).norm.add (memLp_const |t|)).mono (h1.mono (Y.F.le _) le_rfl).aestronglyMeasurable (Eventually.of_forall fun ω => ?_)
  exact (push_size Δ t _ _).trans (le_abs_self _)

theorem quad_le_trace {M : Mt r} (hM : M.PosSemidef) (x : Ev r) : ⟪x, act M x⟫ ≤ M.trace * ‖x‖ ^ 2 := by
  obtain ⟨q, h1, h2⟩ := sq_tilt hM
  refine le_trans (le_of_eq ?_) (act_le_trace h1 h2 x)
  rw [← h2, act_mul, ← act_symm h1, real_inner_self_eq_norm_sq]

/-- A bounded vector that is known at the start costs at most the budget. -/
theorem known_cost {D : Ω → Ev r} (hD : Measurable[Y.F 0] D) (h1 : ∀ ω, ‖D ω‖ ≤ 1) : MemLp D 2 μ ∧ size Y P D ≤ Real.sqrt (budget C P) := by
  have hL : MemLp D 2 μ := MemLp.of_bound (hD.mono (Y.F.le _) le_rfl).aestronglyMeasurable 1 (Eventually.of_forall h1)
  refine ⟨hL, Real.sqrt_le_sqrt ?_⟩
  rw [← one_mul (budget C P)]
  refine cost_dom Y P hL zero_le_one (fun M hM => ?_) fun M hM s h0 hs => ?_
  · rw [one_mul, Matrix.mul_one, trace_second hL]
    refine (integral_mono (ip_int hL (MemLp.act' hL M)) (integrable_const M.trace) fun ω => ?_).trans_eq (by simp)
    refine (quad_le_trace hM _).trans (mul_le_of_le_one_right hM.trace_nonneg ?_)
    exact pow_le_one₀ (norm_nonneg _) (h1 ω)
  · have e : D - μ[D | Y.F s] = 0 := by
      rw [condExp_of_stronglyMeasurable (Y.F.le s) (hD.mono (Y.F.mono h0) le_rfl).stronglyMeasurable (hL.integrable one_le_two), sub_self]
    have e2 : Y.res D s = 0 := by rw [Flow.res, e]; ext i j; simp [second]
    rw [e2, Matrix.mul_zero, Matrix.trace_zero, one_mul]
    have h2 := C.mono s 1 h0 hs le_rfl
    rw [C.last] at h2
    exact trace_mul_nonneg hM h2
end Multi
#print axioms Multi.known_cost
#print axioms Multi.mean_last
#print axioms Multi.meets_move
