import Discrete
import Bands.Moments
/-! The displacements for finer and finer grids can be chosen as a convergent sequence. So the
outputs of the prediction problem have uniformly small energy far from the origin. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
open Access (Input inputs Schedule Delayed)

/-- Decreasing bounded sets that contain midpoints have points that converge. -/
theorem converging {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {K : ℕ → Set H}
    (hK : Antitone K) (hne : ∀ n, (K n).Nonempty) (hmid : ∀ n, ∀ x ∈ K n, ∀ y ∈ K n, (2⁻¹:ℝ) • (x + y) ∈ K n) {B : ℝ} (hB : ∀ x ∈ K 0, ‖x‖ ^ 2 ≤ B) :
    ∃ (x : ℕ → H) (y : H), (∀ n, x n ∈ K n) ∧ Tendsto x atTop (𝓝 y) := by
  let a (n : ℕ) : ℝ := sInf ((fun x : H => ‖x‖ ^ 2) '' K n)
  have hbd (n : ℕ) : BddBelow ((fun x : H => ‖x‖ ^ 2) '' K n) := ⟨0, by rintro _ ⟨x, -, rfl⟩; exact sq_nonneg _⟩
  have ha (n : ℕ) {x : H} (hx : x ∈ K n) : a n ≤ ‖x‖ ^ 2 := csInf_le (hbd n) ⟨x, hx, rfl⟩
  have hmono : Monotone a := fun n m h => csInf_le_csInf (hbd n) ((hne m).image _) (image_mono (hK h))
  have hab (n : ℕ) : a n ≤ B := by
    obtain ⟨x, hx⟩ := hne n
    exact (ha n hx).trans (hB x (hK (Nat.zero_le n) hx))
  have hbdd : BddAbove (range a) := ⟨B, by rintro _ ⟨n, rfl⟩; exact hab n⟩
  have hlim := tendsto_atTop_ciSup hmono hbdd
  have hex (n : ℕ) : ∃ x ∈ K n, ‖x‖ ^ 2 < a n + 1 / ((n:ℝ) + 1) := by
    obtain ⟨_, ⟨x, hx, rfl⟩, h⟩ := Real.lt_sInf_add_pos ((hne n).image fun x : H => ‖x‖ ^ 2) (show (0:ℝ) < 1 / ((n:ℝ) + 1) by positivity)
    exact ⟨x, hx, h⟩
  choose x hx hxa using hex
  have hc : CauchySeq x := by
    refine cauchySeq_of_le_tendsto_0' (fun n => √(2 * (⨆ k, a k) - 2 * a n + 4 * (1 / ((n:ℝ) + 1)))) (fun n m hnm => ?_) ?_
    · rw [dist_eq_norm]
      refine Real.le_sqrt_of_sq_le ?_
      have h1 := parallelogram_law_with_norm ℝ (x n) (x m)
      have h2 := ha n (hmid n _ (hx n) _ (hK hnm (hx m)))
      rw [norm_smul, mul_pow, Real.norm_eq_abs, abs_of_pos (by norm_num : (0:ℝ) < 2⁻¹)] at h2
      have h3 : a m ≤ ⨆ k, a k := le_ciSup hbdd m
      have h4 : 1 / ((m:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
        have : (n:ℝ) ≤ m := by exact_mod_cast hnm
        exact one_div_le_one_div_of_le (by positivity) (by linarith)
      nlinarith [hxa n, hxa m]
    · have h1 : Tendsto (fun n : ℕ => 2 * (⨆ k, a k) - 2 * a n + 4 * (1 / ((n:ℝ) + 1))) atTop (𝓝 (2 * (⨆ k, a k) - 2 * (⨆ k, a k) + 4 * 0)) :=
        (tendsto_const_nhds.sub (hlim.const_mul 2)).add (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul 4)
      have h2 := h1.sqrt
      simpa using h2
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨x, y, hx, hy⟩

variable {r : ℕ} (Δ : Simplex r)

section flow
variable {C : Clock r} {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Flow C (coin r) μ)

/-- The constraints on a displacement for all grids up to size `n`. -/
def Obeys (t v : ℝ) (n : ℕ) (D : Ω → Ev r) : Prop :=
  Meets Y Δ t D ∧ Below (second μ D) (v • 1 + (1 / ((n:ℝ) + 1)) • 1) ∧ ∀ N, 0 < N → N ≤ n → ∀ i : Fin N,
    Below (Y.res D (((i.1 + 1 : ℕ) : ℝ) / N)) (v • (1 - C.S (((i.1 + 1 : ℕ) : ℝ) / N)) + (1 / ((n:ℝ) + 1)) • 1)

theorem below_loose {A B : Mt r} {η η' : ℝ} (h : Below A (B + η • 1)) (hη : η ≤ η') : Below A (B + η' • 1) := fun M hM => by
  refine (h M hM).trans ?_
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have := mul_le_mul_of_nonneg_right hη hM.trace_nonneg
  linarith

theorem below_blend {A B A' B' : Mt r} {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (h : Below A ((1 - q) • A' + q • B')) (ha : Below A' B) (hb : Below B' B) : Below A B :=
  fun M hM => by
    have h2 := h M hM
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_left (ha M hM) (sub_nonneg.mpr h1)
    have h4 := mul_le_mul_of_nonneg_left (hb M hM) h0
    linarith

/-- **The displacements can be chosen as a convergent sequence.** -/
theorem steady {t v : ℝ} (h : ∀ {N : ℕ} {s : Fin N → ℝ}, (∀ i, 0 < s i ∧ s i ≤ 1) → ∀ η : ℝ, 0 < η →
      ∃ D, Meets Y Δ t D ∧ Below (second μ D) (v • 1 + η • 1) ∧ ∀ i, Below (Y.res D (s i)) (v • (1 - C.S (s i)) + η • 1)) :
    ∃ (D : ℕ → Ω → Ev r) (D₀ : Ω → Ev r), (∀ n, Obeys Δ Y t v n (D n)) ∧ Measurable D₀ ∧ MemLp D₀ 2 μ ∧
      Tendsto (fun n => ∫ ω, ‖D n ω - D₀ ω‖ ^ 2 ∂μ) atTop (𝓝 0) := by
  classical
  let K (n : ℕ) : Set (Lp (Ev r) 2 μ) := {f | ∃ (D : Ω → Ev r) (hD : Obeys Δ Y t v n D), f = hD.1.2.1.toLp D}
  have hpos (n : ℕ) : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
  have hK : Antitone K := by
    rintro n m hnm _ ⟨D, ⟨h1, h2, h3⟩, rfl⟩
    have h4 : 1 / ((m:ℝ) + 1) ≤ 1 / ((n:ℝ) + 1) := by
      have : (n:ℝ) ≤ m := by exact_mod_cast hnm
      exact one_div_le_one_div_of_le (by positivity) (by linarith)
    exact ⟨D, ⟨h1, below_loose h2 h4, fun N hN hNn i => below_loose (h3 N hN (hNn.trans hnm) i) h4⟩, rfl⟩
  have hne (n : ℕ) : (K n).Nonempty := by
    let ι := Σ N : Fin (n + 1), Fin N.1
    let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
    obtain ⟨D, h1, h2, h3⟩ := h (s := fun j => (((e j).2.1 + 1 : ℕ) : ℝ) / ((e j).1.1 : ℕ)) (fun j => by
      have h4 : 0 < (e j).1.1 := (Nat.zero_le _).trans_lt (e j).2.2
      have h5 : (0:ℝ) < ((e j).1.1 : ℕ) := by exact_mod_cast h4
      exact ⟨by positivity, (frac_mem h4 (Nat.succ_le_of_lt (e j).2.2)).2⟩) _ (hpos n)
    refine ⟨_, D, ⟨h1, h2, fun N hN hNn i => ?_⟩, rfl⟩
    have h4 : ∀ x : ι, Below (Y.res D (((x.2.1 + 1 : ℕ) : ℝ) / (x.1.1 : ℕ)))
        (v • (1 - C.S (((x.2.1 + 1 : ℕ) : ℝ) / (x.1.1 : ℕ))) + (1 / ((n:ℝ) + 1)) • 1) := fun x => by
      obtain ⟨j, rfl⟩ := e.surjective x
      exact h3 j
    exact h4 ⟨⟨N, Nat.lt_succ_of_le hNn⟩, i⟩
  have hmid (n : ℕ) : ∀ x ∈ K n, ∀ y ∈ K n, (2⁻¹:ℝ) • (x + y) ∈ K n := by
    rintro _ ⟨D, ⟨a1, a2, a3⟩, rfl⟩ _ ⟨E, ⟨b1, b2, b3⟩, rfl⟩
    have h0 : (0:ℝ) ≤ 2⁻¹ := by norm_num
    have h1 : (2⁻¹:ℝ) ≤ 1 := by norm_num
    refine ⟨(1 - (2⁻¹:ℝ)) • D + (2⁻¹:ℝ) • E, ⟨meets_blend Y Δ a1 b1 h0 h1, below_blend h0 h1 (second_blend a1.2.1 b1.2.1 h0 h1) a2 b2,
      fun N hN hNn i => below_blend h0 h1 (res_blend Y a1.2.1 b1.2.1 h0 h1 _) (a3 N hN hNn i) (b3 N hN hNn i)⟩, ?_⟩
    rw [← MemLp.toLp_add, ← MemLp.toLp_const_smul]
    refine MemLp.toLp_congr _ _ (Eventually.of_forall fun ω => ?_)
    simp only [Pi.smul_apply, Pi.add_apply]
    rw [smul_add]; congr 2; norm_num
  have hB : ∀ x ∈ K 0, ‖x‖ ^ 2 ≤ (v + 1) * r := by
    rintro _ ⟨D, ⟨a1, a2, -⟩, rfl⟩
    rw [← real_inner_self_eq_norm_sq, inner_toLp a1.2.1 a1.2.1]
    have h1 := a2 1 PosSemidef.one
    rw [trace_second a1.2.1] at h1
    have h2 : ∫ ω, ⟪D ω, D ω⟫ ∂μ = ∫ ω, ⟪D ω, act (1 : Mt r) (D ω)⟫ ∂μ := integral_congr_ae (Eventually.of_forall fun ω => by simp [act])
    rw [h2]
    refine h1.trans (le_of_eq ?_)
    simp; ring
  obtain ⟨x, y, hx, hy⟩ := converging hK hne hmid hB
  choose D hD hxD using hx
  refine ⟨D, y, hD, (Lp.stronglyMeasurable y).measurable, Lp.memLp y, ?_⟩
  have h1 : Tendsto (fun n => ‖x n - y‖ ^ 2) atTop (𝓝 0) := by
    have := (tendsto_iff_norm_sub_tendsto_zero.mp hy).pow 2
    simpa using this
  refine h1.congr fun n => ?_
  have h2 : x n - y = ((hD n).1.2.1.sub (Lp.memLp y)).toLp (D n - ⇑y) := by
    rw [MemLp.toLp_sub (hD n).1.2.1 (Lp.memLp y), Lp.toLp_coeFn, ← hxD]
  rw [h2, ← real_inner_self_eq_norm_sq, inner_toLp ((hD n).1.2.1.sub (Lp.memLp y)) ((hD n).1.2.1.sub (Lp.memLp y))]
  exact integral_congr_ae (Eventually.of_forall fun ω => by simp only [Pi.sub_apply, real_inner_self_eq_norm_sq])
end flow
end Multi
#print axioms Multi.steady
