import Pursuit.Limits
import Pursuit.OpSure
/-! The possible limits of the joint empirical laws. They are the laws that
pass the maximum tests, and each one is approached along the full sequence. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix TopologicalSpace
open scoped Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- The empirical law of a sample as a probability measure. -/
def empP {n : ℕ} [NeZero n] (w : Fin n → Joint Θ r) : ProbabilityMeasure (Joint Θ r) := ⟨emp w, emp_prob w⟩

/-- `ν` passes the maximum tests at zero temperature. -/
def Passes (P : (Joint Θ r → ℝ) → ℝ) (ν : ProbabilityMeasure (Joint Θ r)) : Prop :=
  ∀ (L B : ℝ) (H : Joint Θ r → ℝ), BL L B H → ∫ x, H x ∂(ν : Measure (Joint Θ r)) ≤ zeroT P H

/-- Index of the countable family of tests. -/
abbrev Idx := ℕ × ℕ × List (ℕ × ℚ)

/-- The countable family of tests. -/
def tst (i : Idx) : Joint Θ r → ℝ := member (denseSeq (Joint Θ r)) i

theorem tst_BL (i : Idx) : BL (i.2.1 : ℝ) (i.1 : ℝ) (tst i : Joint Θ r → ℝ) := member_BL _ i

variable {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]

/-- The log integrals converge for all rational combinations of the family. -/
def Conv (σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)) (P : (Joint Θ r → ℝ) → ℝ)
    (θ : ∀ k, Fin (n k) → Θ) (X : ∀ k, Fin (n k) → Fin (d k) → ℝ) : Prop :=
  ∀ (m : ℕ) (i : Fin m → Idx) (q : Fin m → ℚ), Tendsto (logInt σ (comb (fun j => (q j : ℝ)) fun j => tst (i j)) θ X)
    atTop (𝓝 (P (comb (fun j => (q j : ℝ)) fun j => tst (i j))))

variable {P : (Joint Θ r → ℝ) → ℝ} {θ : ∀ k, Fin (n k) → Θ} {X : ∀ k, Fin (n k) → Fin (d k) → ℝ}

/-- Finitely many averages come close to those of `ν` at once. -/
theorem near (hreg : Regular P) (hcur : Curved P) (hn : Tendsto n atTop atTop)
    (hσ : ∀ k, Rotation.Invariant (σ k)) (hc : Conv σ P θ X) {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Passes P ν) {m : ℕ} (i : Fin m → Idx) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ k in atTop, ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧
      ∀ j, |avg (tst (i j)) (θ k) (X k) U - ∫ x, tst (i j) x ∂(ν : Measure (Joint Θ r))| < δ := by
  let F (j : Fin m) : Joint Θ r → ℝ := tst (i j)
  have hF (j) : BL ((i j).2.1 : ℝ) ((i j).1 : ℝ) (F j) := tst_BL (i j)
  set S : ℝ := ∑ j, ((i j).1 : ℝ) with hS
  have h := approach (J := Fin m) (Q := fun k => Matrix (Fin (d k)) (Fin r) ℝ) (σ := σ) (n := fun k => (n k : ℝ))
    (tendsto_natCast_atTop_atTop.comp hn) (e := fun k U j => avg (F j) (θ k) (X k) U)
    (fun k j => avg_bdd (hF j) (θ k) (X k)) (A := fun k => {U | Uᵀ * U = 1}) (fun k => (hσ k).frame)
    (Λ := fun h => P (comb (fun j => h j) F)) (fun h => by
      refine (conv_real hF hreg (hc m i) fun j => h j).congr fun k => ?_
      rw [logInt]
      congr 1
      funext U
      exact avg_comb _ _ _ _ _) (C := S ^ 2) (fun x k => by
      have b0 := comb_BL hF fun j => x j
      have b1 := comb_BL hF fun j => (x + k) j
      have b2 := comb_BL hF fun j => (x - k) j
      have hg (y : Joint Θ r) : |comb (fun j => k j) F y| ≤ ‖k‖ * S := by
        refine ((comb_BL hF fun j => k j).bdd y).trans ?_
        rw [hS, Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
        have := PiLp.norm_apply_le k j
        rwa [Real.norm_eq_abs] at this
      have h3 := hcur (b0.mono (le_max_left _ _) (le_max_left _ _))
        (b1.mono ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_left _ _).trans (le_max_right _ _)))
        (b2.mono ((le_max_right _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _)))
        (fun y => comb_add (fun j => x j) (fun j => k j) F y) (fun y => comb_sub (fun j => x j) (fun j => k j) F y) hg
      rw [mul_pow] at h3
      linarith) (y := fun j => ∫ x, F j x ∂(ν : Measure (Joint Θ r))) (fun h _ => by
      have b := comb_BL hF fun j => h j
      refine ⟨zeroT P (comb (fun j => h j) F), ?_, ?_⟩
      · refine (le_of_eq ?_).trans (hν _ _ _ b)
        simp only [comb]
        rw [integral_finsetSum _ fun j _ => ((hF j).integrable _).const_mul _]
        exact Finset.sum_congr rfl fun j _ => (integral_const_mul _ _).symm
      · refine (hreg.zero_tendsto b).congr fun t => ?_
        congr 2
        funext y
        simp only [comb, Finset.mul_sum, PiLp.smul_apply, smul_eq_mul, mul_assoc]) hδ
  exact h.mono fun k ⟨U, hU, hj⟩ => ⟨U, hU, hj⟩

/-- A law that passes the tests is approached along the full sequence. -/
theorem attained (hreg : Regular P) (hcur : Curved P) (hn : Tendsto n atTop atTop)
    (hσ : ∀ k, Rotation.Invariant (σ k)) (hc : Conv σ P θ X) {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Passes P ν) : ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
      Tendsto (fun k => empP (sample (θ k) (U k) (X k))) atTop (𝓝 ν) := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Idx
  let p (k m : ℕ) : Prop := ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ ∀ j < m,
    |avg (tst (e j)) (θ k) (X k) U - ∫ x, tst (e j) x ∂(ν : Measure (Joint Θ r))| < 1 / ((m:ℝ) + 1)
  have hp0 (k) : p k 0 := by
    obtain ⟨U, hU⟩ := (hσ k).frame.exists
    exact ⟨U, hU, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  have hp (m) : ∀ᶠ k in atTop, p k m := by
    refine (near hreg hcur hn hσ hc hν (fun j : Fin m => e j) (δ := 1 / ((m:ℝ) + 1)) (by positivity)).mono ?_
    rintro k ⟨U, hU, h⟩
    exact ⟨U, hU, fun j hj => h ⟨j, hj⟩⟩
  choose U hU hUj using fun k => Nat.findGreatest_spec (P := p k) (Nat.zero_le k) (hp0 k)
  refine ⟨U, hU, member_converge (denseRange_denseSeq _) fun i => ?_⟩
  obtain ⟨j, rfl⟩ := he i
  have hint (k) : ∫ x, member (denseSeq (Joint Θ r)) (e j) x ∂(empP (sample (θ k) (U k) (X k)) : Measure (Joint Θ r)) =
      avg (tst (e j)) (θ k) (X k) (U k) := avg_emp (tst_BL (e j)) _ _ _
  simp_rw [hint]
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [hp (max m (j + 1)), eventually_ge_atTop (max m (j + 1))] with k h1 h2
  have h3 := Nat.le_findGreatest h2 h1
  have h4 := hUj k j (lt_of_lt_of_le (Nat.lt_succ_self j) ((le_max_right _ _).trans h3))
  rw [Real.dist_eq]
  refine (h4.trans_le ?_).trans hm
  have h5 : (m:ℝ) ≤ (Nat.findGreatest (p k) k : ℝ) := by exact_mod_cast (le_max_left _ _).trans h3
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

/-- Averages along any choice of frames stay below the value at zero temperature. -/
theorem limit_le_zero (hreg : Regular P) (hσ : ∀ k, Rotation.Invariant (σ k)) (hc : Conv σ P θ X) {K M : ℝ}
    (hM : 0 ≤ M) (hd : ∀ᶠ k in atTop, (d k : ℝ) ≤ K * n k) (hop : ∀ᶠ k in atTop, Op M (X k)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ} (hU : ∀ j, (U j)ᵀ * U j = 1)
    (i : Idx) {a : ℝ} (ha : Tendsto (fun j => avg (tst i) (θ (φ j)) (X (φ j)) (U j)) atTop (𝓝 a)) :
    a ≤ zeroT P (tst i) := by
  set F : Joint Θ r → ℝ := tst i with hFd
  have hF : BL (i.2.1 : ℝ) (i.1 : ℝ) F := tst_BL i
  have hL : (0:ℝ) ≤ i.2.1 := Nat.cast_nonneg _
  have step (b : ℕ) (hb : 0 < b) {η : ℝ} (hη : 0 < η) :
      a ≤ zeroT P F + i.2.1 * M * η + K * r * Real.log (1 + 2 * Real.sqrt r / η) / b := by
    have hb0 : (0:ℝ) < b := by exact_mod_cast hb
    have h1 : Tendsto (logInt σ (fun x => (b:ℝ) * F x) θ X) atTop (𝓝 (P fun x => (b:ℝ) * F x)) := by
      have h := hc 1 (fun _ => i) (fun _ => (b:ℚ))
      have e1 : (comb (fun _ : Fin 1 => (((b:ℚ)) : ℝ)) fun _ => tst i) = fun x : Joint Θ r => (b:ℝ) * F x := by
        funext x; simp [comb, hFd]
      rwa [e1] at h
    have h2 : b * a ≤ P (fun x => (b:ℝ) * F x) + b * i.2.1 * M * η + K * r * Real.log (1 + 2 * Real.sqrt r / η) := by
      refine le_of_tendsto_of_tendsto (ha.const_mul (b:ℝ)) (((h1.comp hφ).add_const _).add_const _) ?_
      filter_upwards [hφ.eventually hd, hφ.eventually hop] with j h3 h4
      have h5 := avg_le_lm (mul_nonneg (abs_nonneg (b:ℝ)) hL) hM (hF.scale b) (θ (φ j)) h4 (NeZero.ne _) h3
        (hσ (φ j)) (hU j) hη
      rw [avg_mul, abs_of_pos hb0] at h5
      exact h5
    have h6 := hreg.le_zero hF hb0
    rw [div_le_iff₀ hb0] at h6
    have h7 : b * a ≤ b * (zeroT P F + i.2.1 * M * η + K * r * Real.log (1 + 2 * Real.sqrt r / η) / b) := by
      have : (b:ℝ) * (K * r * Real.log (1 + 2 * Real.sqrt r / η) / b) = K * r * Real.log (1 + 2 * Real.sqrt r / η) := by
        field_simp
      rw [mul_add, this]; linarith
    exact le_of_mul_le_mul_left h7 hb0
  have step2 {η : ℝ} (hη : 0 < η) : a ≤ zeroT P F + i.2.1 * M * η := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat (K * r * Real.log (1 + 2 * Real.sqrt r / η))).const_add
      (zeroT P F + i.2.1 * M * η)
    rw [add_zero] at h
    exact ge_of_tendsto h ((eventually_gt_atTop 0).mono fun b hb => step b hb hη)
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h := step2 (η := ε / (i.2.1 * M + 1)) (by positivity)
  refine h.trans (add_le_add le_rfl ?_)
  rw [mul_div_assoc', div_le_iff₀ (by positivity)]
  nlinarith

/-- Every weak limit point passes the tests. -/
theorem necessary (hreg : Regular P) (hσ : ∀ k, Rotation.Invariant (σ k)) (hc : Conv σ P θ X) {K M : ℝ}
    (hM : 0 ≤ M) (hd : ∀ᶠ k in atTop, (d k : ℝ) ≤ K * n k) (hop : ∀ᶠ k in atTop, Op M (X k)) {φ : ℕ → ℕ}
    (hφ : Tendsto φ atTop atTop) {U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ} (hU : ∀ j, (U j)ᵀ * U j = 1)
    {ν : ProbabilityMeasure (Joint Θ r)}
    (hν : Tendsto (fun j => empP (sample (θ (φ j)) (U j) (X (φ j)))) atTop (𝓝 ν)) : Passes P ν := by
  intro L B H hH
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨i, h1, h2⟩ := member_integral (denseRange_denseSeq (Joint Θ r)) hH (ν : Measure (Joint Θ r)) hε
  have hF := tst_BL (Θ := Θ) (r := r) i
  let f : BoundedContinuousFunction (Joint Θ r) ℝ :=
    BoundedContinuousFunction.ofNormedAddCommGroup (tst i) hF.lipschitz.continuous i.1 hF.bdd
  have h3 := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hν f
  have h4 : Tendsto (fun j => avg (tst i) (θ (φ j)) (X (φ j)) (U j)) atTop
      (𝓝 (∫ x, tst i x ∂(ν : Measure (Joint Θ r)))) := h3.congr fun j => avg_emp hF _ _ _
  have h5 := limit_le_zero hreg hσ hc hM hd hop hφ hU i h4
  have h6 := hreg.zero_mono hF hH h1
  change _ ≤ ∫ x, tst i x ∂(ν : Measure (Joint Θ r)) at h2
  linarith

/-- **The possible laws at fixed marks.** Suppose that for each bounded
Lipschitz test the log integral over frames converges almost surely to a
variational pressure. Almost surely, for all laws `ν` at once, these are
equivalent: `ν` passes the maximum tests; `ν` is the limit of joint empirical
laws along the full sequence; `ν` is a limit along some subsequence. -/
theorem possible_laws {c K : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hK : 0 ≤ K)
    (hd : ∀ᶠ k in atTop, (d k : ℝ) ≤ K * n k) (hσ : ∀ k, Rotation.Invariant (σ k))
    {Q : Type*} {cost : Q → ℝ} {steps : Q → Steps r} (hs : ∀ q, Good (steps q))
    (hm : ∀ q, ∀ s ∈ steps q, s.1 ≤ 1) {ρ : Measure Θ} [IsProbabilityMeasure ρ]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {θ : ∀ k, Ω → Fin (n k) → Θ} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k))
    (hP : ∀ (L B : ℝ) (H : Joint Θ r → ℝ), BL L B H → ∀ᵐ ω ∂μ,
      Tendsto (logInt σ H (fun k => θ k ω) fun k => X k ω) atTop (𝓝 (pressure cost steps ρ H))) :
    ∀ᵐ ω ∂μ, ∀ ν : ProbabilityMeasure (Joint Θ r), List.TFAE [
      Passes (pressure cost steps ρ) ν,
      ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
        Tendsto (fun k => empP (sample (θ k ω) (U k) (X k ω))) atTop (𝓝 ν),
      ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ U : ∀ j, Matrix (Fin (d (φ j))) (Fin r) ℝ, (∀ j, (U j)ᵀ * U j = 1) ∧
        Tendsto (fun j => empP (sample (θ (φ j) ω) (U j) (X (φ j) ω))) atTop (𝓝 ν)] := by
  have hreg := regular_of_limit hP
  have hcur : Curved (pressure cost steps ρ : (Joint Θ r → ℝ) → ℝ) :=
    fun h h₁ h₂ e₁ e₂ hg => pressure_pair hs hm h h₁ h₂ e₁ e₂ hg
  have hn' : Tendsto n atTop atTop := by
    rw [← tendsto_natCast_atTop_iff (R := ℝ)]
    exact tendsto_atTop_mono' _ hn (tendsto_natCast_atTop_atTop.const_mul_atTop hc)
  have hconv : ∀ᵐ ω ∂μ, Conv σ (pressure cost steps ρ) (fun k => θ k ω) fun k => X k ω := by
    simp only [Conv]
    rw [ae_all_iff]; intro m
    rw [ae_all_iff]; intro i
    rw [ae_all_iff]; intro q
    exact hP _ _ _ (comb_BL (fun j => tst_BL (i j)) _)
  have hM : 0 ≤ opConst K := by rw [opConst]; positivity
  filter_upwards [hconv, op_sure hc hn hK hd hX hlaw] with ω h1 h2 ν
  tfae_have 1 → 2 := fun h => attained hreg hcur hn' hσ h1 h
  tfae_have 2 → 3 := fun ⟨U, hU, h⟩ => ⟨id, strictMono_id, U, hU, h⟩
  tfae_have 3 → 1 := fun ⟨φ, hφ, U, hU, h⟩ => necessary hreg hσ h1 hM hd h2 hφ.tendsto_atTop hU h
  tfae_finish

end Projection.Law
#print axioms Projection.Law.possible_laws
