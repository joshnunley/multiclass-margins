import Pursuit.Avg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Probability.Moments.SubGaussian
/-! The variational pressure of a bounded Lipschitz test, and its curvature.
Each path gives a list of steps, a mass and the law of an increment. The mark
is averaged after the recursion. -/
open MeasureTheory ProbabilityTheory Set WithLp
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

section Algebra
variable {T : Type*} [PseudoMetricSpace T] {L B L' B' : ℝ} {f g : T → ℝ}

theorem BL.mono (h : BL L B f) (hL : L ≤ L') (hB : B ≤ B') : BL L' B' f where
  lip x y := (h.lip x y).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hL dist_nonneg))
  bdd x := (h.bdd x).trans hB

theorem BL.abs_sub (h : BL L B f) (x y : T) : |f x - f y| ≤ L * dist x y := by
  have h1 := h.lip x y
  have h2 := h.lip y x
  rw [dist_comm] at h2
  rw [abs_le]; constructor <;> linarith

theorem BL.scale (h : BL L B f) (c : ℝ) : BL (|c| * L) (|c| * B) (fun x => c * f x) where
  lip x y := by
    have h1 := mul_le_mul_of_nonneg_left (h.abs_sub x y) (abs_nonneg c)
    rw [← abs_mul, mul_sub] at h1
    have := (le_abs_self _).trans h1
    linarith
  bdd x := by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.bdd x) (abs_nonneg c)

theorem BL.zero : BL 0 0 (fun _ : T => (0:ℝ)) where
  lip x y := by simp
  bdd x := by simp

/-- Finite linear combinations. -/
def comb {J : Type*} [Fintype J] (h : J → ℝ) (F : J → T → ℝ) (x : T) : ℝ := ∑ i, h i * F i x

theorem comb_BL {J : Type*} [Fintype J] {L B : J → ℝ} {F : J → T → ℝ} (hF : ∀ i, BL (L i) (B i) (F i))
    (h : J → ℝ) : BL (∑ i, |h i| * L i) (∑ i, |h i| * B i) (comb h F) where
  lip x y := by
    rw [comb, comb, Finset.sum_mul, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => ((hF i).scale (h i)).lip x y
  bdd x := (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => ((hF i).scale (h i)).bdd x)

theorem comb_add {J : Type*} [Fintype J] (h k : J → ℝ) (F : J → T → ℝ) (x : T) :
    comb (h + k) F x = comb h F x + comb k F x := by
  simp [comb, add_mul, Finset.sum_add_distrib]

theorem comb_sub {J : Type*} [Fintype J] (h k : J → ℝ) (F : J → T → ℝ) (x : T) :
    comb (h - k) F x = comb h F x - comb k F x := by
  simp [comb, sub_mul, Finset.sum_sub_distrib]
end Algebra

variable {r : ℕ} {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Steps of a recursion: a mass and the law of an increment, first step outermost. -/
abbrev Steps (r : ℕ) := List (ℝ × Measure (EuclideanSpace ℝ (Fin r)))

/-- The recursion for a test, averaged over the mark. -/
def value (l : Steps r) (ρ : Measure Θ) (H : Joint Θ r → ℝ) : ℝ :=
  ∫ θ, chain l (fun z => H (toLp 2 (θ, z))) 0 ∂ρ

/-- The variational pressure. -/
def pressure {Q : Type*} (cost : Q → ℝ) (steps : Q → Steps r) (ρ : Measure Θ) (H : Joint Θ r → ℝ) : ℝ :=
  ⨅ q, cost q + value (steps q) ρ H

theorem dist_score (θ : Θ) (x y : EuclideanSpace ℝ (Fin r)) :
    dist (toLp 2 (θ, x) : Joint Θ r) (toLp 2 (θ, y)) = ‖x - y‖ := by
  rw [WithLp.prod_dist_eq_of_L2]
  change √(dist θ θ ^ 2 + dist x y ^ 2) = _
  rw [dist_self, zero_pow two_ne_zero, zero_add, Real.sqrt_sq dist_nonneg, dist_eq_norm]

theorem dist_mark (θ η : Θ) (x : EuclideanSpace ℝ (Fin r)) :
    dist (toLp 2 (θ, x) : Joint Θ r) (toLp 2 (η, x)) = dist θ η := by
  rw [WithLp.prod_dist_eq_of_L2]
  change √(dist θ η ^ 2 + dist x x ^ 2) = _
  rw [dist_self, zero_pow two_ne_zero, add_zero, Real.sqrt_sq dist_nonneg]

theorem BL.section {L B : ℝ} {H : Joint Θ r → ℝ} (h : BL L B H) (θ : Θ) :
    Tame L B (fun z => H (toLp 2 (θ, z))) where
  lip x y := by have := h.lip (toLp 2 (θ, x)) (toLp 2 (θ, y)); rwa [dist_score] at this
  bdd x := h.bdd _

theorem BL.recursion {L B : ℝ} {H : Joint Θ r → ℝ} (h : BL L B H) {l : Steps r} (hl : Good l) :
    BL L B (fun θ => chain l (fun z => H (toLp 2 (θ, z))) 0) where
  lip θ η := chain_le (h.section θ) (h.section η) hl fun u => by
    have := h.lip (toLp 2 (θ, 0 + u)) (toLp 2 (η, 0 + u)); rwa [dist_mark] at this
  bdd θ := (chain_tame (h.section θ) hl).bdd 0

variable {ρ : Measure Θ} [IsProbabilityMeasure ρ]

theorem value_bound {L B : ℝ} {H : Joint Θ r → ℝ} (h : BL L B H) {l : Steps r} (hl : Good l) :
    |value l ρ H| ≤ B := by
  have h1 := h.recursion hl
  refine (abs_integral_le_integral_abs).trans ?_
  calc _ ≤ ∫ _, B ∂ρ := integral_mono (h1.integrable ρ).abs (integrable_const _) h1.bdd
    _ = B := by simp

/-- Curvature of one recursion. -/
theorem value_pair {L B b : ℝ} {H H₁ H₂ g : Joint Θ r → ℝ} (h : BL L B H) (h₁ : BL L B H₁) (h₂ : BL L B H₂)
    (e₁ : ∀ x, H₁ x = H x + g x) (e₂ : ∀ x, H₂ x = H x - g x) (hg : ∀ x, |g x| ≤ b) {l : Steps r}
    (hl : Good l) (hm : ∀ s ∈ l, s.1 ≤ 1) : value l ρ H₁ + value l ρ H₂ ≤ 2 * value l ρ H + b ^ 2 := by
  have key (θ : Θ) : chain l (fun z => H₁ (toLp 2 (θ, z))) 0 + chain l (fun z => H₂ (toLp 2 (θ, z))) 0 ≤
      2 * chain l (fun z => H (toLp 2 (θ, z))) 0 + b ^ 2 := by
    have hc := chain_pair (c := 2 * Real.exp (b ^ 2 / 2)) (h.section θ) (h₁.section θ) (h₂.section θ)
      (fun x => by
        have h3 := Real.cosh_le_exp_half_sq (g (toLp 2 (θ, x)))
        have h4 : Real.exp (g (toLp 2 (θ, x)) ^ 2 / 2) ≤ Real.exp (b ^ 2 / 2) := by
          have := sq_le_sq' (abs_le.mp (hg (toLp 2 (θ, x)))).1 (abs_le.mp (hg (toLp 2 (θ, x)))).2
          exact Real.exp_le_exp.mpr (by linarith)
        rw [e₁, e₂, add_sub_cancel_left, sub_sub_cancel_left]
        rw [Real.cosh_eq] at h3
        linarith) hl hm 0
    set u := chain l (fun z => H₁ (toLp 2 (θ, z))) 0
    set v := chain l (fun z => H₂ (toLp 2 (θ, z))) 0
    set w := chain l (fun z => H (toLp 2 (θ, z))) 0
    have h5 : 2 * Real.exp ((u - w + (v - w)) / 2) ≤ Real.exp (u - w) + Real.exp (v - w) := by
      have a1 : Real.exp (u - w) = Real.exp ((u - w) / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      have a2 : Real.exp (v - w) = Real.exp ((v - w) / 2) ^ 2 := by rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [a1, a2, add_div, Real.exp_add]
      nlinarith [sq_nonneg (Real.exp ((u - w) / 2) - Real.exp ((v - w) / 2))]
    have h6 : Real.exp ((u - w + (v - w)) / 2) ≤ Real.exp (b ^ 2 / 2) := by linarith
    have := Real.exp_le_exp.mp h6
    linarith
  have i := (h.recursion hl).integrable ρ
  have i₁ := (h₁.recursion hl).integrable ρ
  have i₂ := (h₂.recursion hl).integrable ρ
  calc value l ρ H₁ + value l ρ H₂ = ∫ θ, (chain l (fun z => H₁ (toLp 2 (θ, z))) 0 +
        chain l (fun z => H₂ (toLp 2 (θ, z))) 0) ∂ρ := (integral_add i₁ i₂).symm
    _ ≤ ∫ θ, (2 * chain l (fun z => H (toLp 2 (θ, z))) 0 + b ^ 2) ∂ρ :=
        integral_mono (i₁.add i₂) ((i.const_mul 2).add (integrable_const _)) key
    _ = _ := by rw [integral_add (i.const_mul 2) (integrable_const _), integral_const_mul]; simp [value]

/-- The infimum over paths keeps the curvature bound. -/
theorem pressure_pair {Q : Type*} {cost : Q → ℝ} {steps : Q → Steps r} (hs : ∀ q, Good (steps q))
    (hm : ∀ q, ∀ s ∈ steps q, s.1 ≤ 1) {L B b : ℝ} {H H₁ H₂ g : Joint Θ r → ℝ} (h : BL L B H)
    (h₁ : BL L B H₁) (h₂ : BL L B H₂) (e₁ : ∀ x, H₁ x = H x + g x) (e₂ : ∀ x, H₂ x = H x - g x)
    (hg : ∀ x, |g x| ≤ b) :
    pressure cost steps ρ H₁ + pressure cost steps ρ H₂ ≤ 2 * pressure cost steps ρ H + b ^ 2 := by
  have hbd {G : Joint Θ r → ℝ} (hG : BL L B G) :
      BddBelow (range fun q => cost q + value (steps q) ρ G) ↔ BddBelow (range cost) := by
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨a - B, ?_⟩
      rintro _ ⟨q, rfl⟩
      have h1 := ha ⟨q, rfl⟩
      have h2 := (abs_le.mp (value_bound (ρ := ρ) hG (hs q))).2
      simp only at h1; linarith
    · rintro ⟨a, ha⟩
      refine ⟨a - B, ?_⟩
      rintro _ ⟨q, rfl⟩
      have h1 := ha ⟨q, rfl⟩
      have h2 := (abs_le.mp (value_bound (ρ := ρ) hG (hs q))).1
      simp only; linarith
  rcases isEmpty_or_nonempty Q with hQ | hQ
  · simp only [pressure, Real.iInf_of_isEmpty]; nlinarith [sq_nonneg b]
  by_cases hb : BddBelow (range cost)
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨q, hq⟩ := exists_lt_of_ciInf_lt
      (show pressure cost steps ρ H < pressure cost steps ρ H + ε / 2 by linarith)
    have a1 := ciInf_le ((hbd h₁).mpr hb) q
    have a2 := ciInf_le ((hbd h₂).mpr hb) q
    have a3 := value_pair (ρ := ρ) h h₁ h₂ e₁ e₂ hg (hs q) (hm q)
    change pressure cost steps ρ H₁ ≤ _ at a1
    change pressure cost steps ρ H₂ ≤ _ at a2
    linarith
  · have z {G : Joint Θ r → ℝ} (hG : BL L B G) : pressure cost steps ρ G = 0 :=
      Real.iInf_of_not_bddBelow fun hh => hb ((hbd hG).mp hh)
    rw [z h, z h₁, z h₂]; nlinarith [sq_nonneg b]

end Projection.Law
#print axioms Projection.Law.value_pair
#print axioms Projection.Law.pressure_pair
