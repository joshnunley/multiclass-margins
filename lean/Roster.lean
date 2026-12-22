import Chart
import Access.Groups
import Label
/-! The rows of a good transcript whose first requests read the labels satisfy the finite
conditions on laws of rows with labels. The estimates of the tests and of the output adapt those of
`Access.cells_test` and `Access.cells_near_out`. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Rows gauss Schedule probe unif gains shifts cells coef)
open Access.Exposure
variable {n d r J N : ℕ}

section Output
variable {q : ℕ → Query (Fin n) (Fin d)} {τ : ℝ} {ξ : ℕ → (Fin d → ℝ) × (Fin n → ℝ)} {b : ℕ → Fin r → ℝ} {p s : ℕ → ℕ}

/-- The mean square difference between the rows of the output and those of the row law. -/
theorem output_gap (hn : 0 < n) (h0 : 0 < τ) (h1 : τ ≤ 1) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p) (hs : Monotone s)
    (hp0 : p 0 = 0) (hs0 : s 0 = 0) (hpJ : p J = N) (hsJ : s J = N) {u : ℝ}
    (hu : |√(d / n) - u| ≤ τ) (hz : ∀ k < N, (rgt q ξ k ⬝ᵥ rgt q ξ k) • b k = b k)
    {Y : Matrix (Fin n) (Fin r) ℝ} (hY : ∀ i, Y i = ∑ k ∈ Finset.range N, img q ξ k i • b k) :
    ∑ i, (Y i - Access.out u (gains J ξ b p i, shifts J q ξ b s i)) ⬝ᵥ (Y i - Access.out u (gains J ξ b p i, shifts J q ξ b s i)) ≤
      n * (2 * r * ((|u| + 2) ^ 2 + 1) * τ) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs1 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hlen : ∀ k < N, lft q ξ k ≠ 0 → |len q ξ k - u * √n| ≤ τ * (|u| + 2) * √n := by
    intro k hk hl
    have k1 := hG.len k hk hl
    rw [Fintype.card_fin] at k1
    have k2 : √(d : ℝ) = √(d / n) * √n := by
      rw [← Real.sqrt_mul (by positivity), div_mul_cancel₀ _ hn'.ne']
    have k3 : √(d / n : ℝ) ≤ |u| + 1 := by
      have := (abs_le.1 hu).2
      linarith [le_abs_self u]
    have k4 : |√(d : ℝ) - u * √n| ≤ τ * √n := by
      rw [k2, ← sub_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
      exact mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg _)
    have k5 : τ * √(d : ℝ) ≤ τ * ((|u| + 1) * √n) := by
      rw [k2]; gcongr
    calc |len q ξ k - u * √n| = |(len q ξ k - √d) + (√d - u * √n)| := by congr 1; ring
      _ ≤ τ * ((|u| + 1) * √n) + τ * √n := (abs_add_le _ _).trans (add_le_add (k1.trans k5) k4)
      _ = _ := by ring
  have herr : ∀ i, Y i - Access.out u (gains J ξ b p i, shifts J q ξ b s i) =
      ∑ k ∈ Finset.range N, ((len q ξ k - u * √n) * lft q ξ k i -
        ∑ l ∈ Finset.range (k + 1), (lft q ξ l ⬝ᵥ (ξ k).2) * lft q ξ l i) • b k := by
    intro i
    have e1 : Access.out u (gains J ξ b p i, shifts J q ξ b s i) =
        ∑ k ∈ Finset.range N, ((ξ k).2 i + u * (√n * lft q ξ k i)) • b k := by
      have e2 : Access.incr (gains J ξ b p i, shifts J q ξ b s i) = ∑ k ∈ Finset.range N, (ξ k).2 i • b k := by
        rw [← hpJ, ← Access.blocks_all hp hp0]; rfl
      have e3 : Access.disp (gains J ξ b p i, shifts J q ξ b s i) = ∑ k ∈ Finset.range N, (√n * lft q ξ k i) • b k := by
        rw [← hsJ, ← Access.blocks_all hs hs0]; rfl
      rw [Access.out, e2, e3, Finset.smul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ => by rw [smul_smul, ← add_smul]
    rw [hY, e1, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k hk => ?_
    have e4 : img q ξ k i • b k = (len q ξ k * lft q ξ k i + ((ξ k).2 i -
        ∑ l ∈ Finset.range (k + 1), (lft q ξ l ⬝ᵥ (ξ k).2) * lft q ξ l i)) • b k := by
      conv_rhs => rw [← hz k (Finset.mem_range.1 hk), smul_smul]
      rw [img_eq]
      congr 1
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul]
      ring
    rw [e4, ← sub_smul]
    congr 1; ring
  have e1 : ∀ i, (Y i - Access.out u (gains J ξ b p i, shifts J q ξ b s i)) ⬝ᵥ (Y i - Access.out u (gains J ξ b p i, shifts J q ξ b s i)) =
      ∑ l, (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) * lft q ξ k i -
        stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2 := by
    intro i
    rw [herr, Access.len_smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    congr 1
    rw [stair]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  simp only [e1]
  rw [Finset.sum_comm]
  have e2 : ∀ l : Fin r, ∑ i, (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) *
      lft q ξ k i - stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2 ≤ n * (2 * ((|u| + 2) ^ 2 + 1) * τ) := by
    intro l
    have f1 : ∑ i, (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) * lft q ξ k i) ^ 2 ≤ τ * (|u| + 2) ^ 2 * n := by
      have f2 : ∀ i, ∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) * lft q ξ k i =
          ∑ k ∈ Finset.range N, (if lft q ξ k = 0 then 0 else b k l * (len q ξ k - u * √n)) * lft q ξ k i := by
        intro i
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs with h
        · simp [h]
        · rfl
      simp only [f2]
      refine (Access.lft_lin q ξ _ _).trans ?_
      calc ∑ k ∈ Finset.range N, (if lft q ξ k = 0 then 0 else b k l * (len q ξ k - u * √n)) ^ 2 ≤
            ∑ k ∈ Finset.range N, b k l ^ 2 * (τ * (|u| + 2) * √n) ^ 2 := by
            refine Finset.sum_le_sum fun k hk => ?_
            split_ifs with h
            · rw [zero_pow two_ne_zero]; positivity
            · rw [mul_pow]
              refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
              exact sq_le_sq' (abs_le.1 (hlen k (Finset.mem_range.1 hk) h)).1 (abs_le.1 (hlen k (Finset.mem_range.1 hk) h)).2
        _ = τ * τ * (|u| + 2) ^ 2 * n := by
            rw [← Finset.sum_mul, Access.gram_entry hb, mul_pow, mul_pow, hs1]; ring
        _ ≤ τ * 1 * (|u| + 2) ^ 2 * n := by gcongr
        _ = _ := by ring
    have f3 : ∑ i, (stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2 ≤ τ * n := by
      have f4 := hG.stair fun k => b k l
      rw [Access.gram_entry hb, mul_one, Fintype.card_fin] at f4
      simpa [dotProduct, sq] using f4
    calc _ ≤ ∑ i, (2 * (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) * lft q ξ k i) ^ 2 +
            2 * (stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i) ^ 2) := by
          refine Finset.sum_le_sum fun i _ => ?_
          nlinarith [sq_nonneg (∑ k ∈ Finset.range N, (b k l * (len q ξ k - u * √n)) *
            lft q ξ k i + stair (lft q ξ) (fun k => (ξ k).2) N (fun k => b k l) i)]
      _ ≤ 2 * (τ * (|u| + 2) ^ 2 * n) + 2 * (τ * n) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum fun l _ => e2 l).trans (le_of_eq ?_)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- The tests of the rows, with a function of the row that is known from the start. -/
theorem tinted_test (hn : 0 < n) (hG : Good q N τ ξ)
    (hb : ∑ k ∈ Finset.range N, vecMulVec (b k) (b k) = 1) (hp : Monotone p) (hs : Monotone s)
    (hp0 : p 0 = 0) (hs0 : s 0 = 0) (hpJ : p J = N) (hsJ : s J = N) (hK : ∀ j < J, Known q (p j) (s (j + 1)))
    {K₀ : ℕ} (hK0 : Known q 0 K₀) (hKN : K₀ ≤ N) {f : Fin n → ℝ} (hf : (sim q ξ K₀).1 *ᵥ f = f)
    (j : Fin J) (a t : Fin J → Fin r → ℝ) (v : Fin r → ℝ) {θ : ℝ} (hθ : θ = 0 ∨ θ = -(Real.pi / 2))
    (ha : ∑ i, a i ⬝ᵥ a i + v ⬝ᵥ v ≤ τ⁻¹) (ht : 2 * ∑ i, t i ⬝ᵥ t i + 2 * ((n:ℝ)⁻¹ * (f ⬝ᵥ f)) ≤ τ⁻¹) :
    |(n:ℝ)⁻¹ * ∑ i, Real.cos (θ + (probe j a t (gains J ξ b p i, shifts J q ξ b s i) + f i + gains J ξ b p i j ⬝ᵥ v)) -
      Real.exp (-(v ⬝ᵥ (∑ k ∈ Finset.range (p (j + 1)), vecMulVec (b k) (b k) -
        ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k)) *ᵥ v) / 2) *
        ((n:ℝ)⁻¹ * ∑ i, Real.cos (θ + (probe j a t (gains J ξ b p i, shifts J q ξ b s i) + f i)))| ≤ τ := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs1 : √(n : ℝ) ^ 2 = n := Real.sq_sqrt hn'.le
  have hsn : √(n:ℝ) ≠ 0 := (Real.sqrt_pos.mpr hn').ne'
  let a' : Fin J → Fin r → ℝ := fun i => if i.1 < j.1 then a i else if i = j then v else 0
  have ha' : ∑ i, a' i ⬝ᵥ a' i ≤ τ⁻¹ := by
    refine le_trans ?_ ha
    have e1 : ∀ i, a' i ⬝ᵥ a' i ≤ a i ⬝ᵥ a i + if i = j then v ⬝ᵥ v else 0 := by
      intro i
      by_cases h1 : i.1 < j.1
      · have h2 : i ≠ j := fun h => by rw [h] at h1; exact lt_irrefl _ h1
        have h3 : a' i = a i := if_pos h1
        rw [h3, if_neg h2, add_zero]
      · by_cases h2 : i = j
        · simp only [a', h2, lt_irrefl, if_false, if_true]
          linarith [Access.dot_nonneg' (a j)]
        · simp only [a', h1, h2, if_false, dotProduct_zero, add_zero]
          exact Access.dot_nonneg' _
    refine (Finset.sum_le_sum fun i _ => e1 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib]
    simp
  let A := coef p a' b
  let C := coef s t b
  let c (k : ℕ) : ℝ := (√(n:ℝ))⁻¹ * (lft q ξ k ⬝ᵥ f)
  -- the function is a combination of the first directions
  have hfs (i : Fin n) : f i = ∑ k ∈ Finset.range K₀, (lft q ξ k ⬝ᵥ f) * lft q ξ k i := by
    conv_lhs => rw [← hf, sim_A, sum_mulVec]
    simp only [vecMulVec_mulVec, op_smul_eq_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have hcs : ∑ k ∈ Finset.range K₀, c k ^ 2 = (n:ℝ)⁻¹ * (f ⬝ᵥ f) := by
    have h1 : f ⬝ᵥ f = ∑ k ∈ Finset.range K₀, (lft q ξ k ⬝ᵥ f) ^ 2 := by
      have h2 : f ⬝ᵥ f = ((sim q ξ K₀).1 *ᵥ f) ⬝ᵥ f := by rw [hf]
      rw [h2, sim_A, sum_mulVec, sum_dotProduct]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [vecMulVec_mulVec, op_smul_eq_smul, smul_dotProduct, smul_eq_mul, _root_.sq]
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_pow, inv_pow, hs1]
  let S' := max (s (j + 1)) K₀
  let C' (k : ℕ) : ℝ := (if k < s (j + 1) then C k else 0) + if k < K₀ then c k else 0
  have hA := (Access.coef_sq hp hp0 hpJ hb a').trans ha'
  have hjN : p (j + 1) ≤ N := by rw [← hpJ]; exact hp j.2
  have hsN : s (j + 1) ≤ N := by rw [← hsJ]; exact hs j.2
  have hC : ∑ k ∈ Finset.range N, C' k ^ 2 ≤ τ⁻¹ := by
    have h1 : ∑ k ∈ Finset.range N, C' k ^ 2 ≤ ∑ k ∈ Finset.range N, (2 * C k ^ 2 + 2 * if k < K₀ then c k ^ 2 else 0) := by
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [C']
      split_ifs <;> nlinarith [sq_nonneg (C k - c k), sq_nonneg (C k), sq_nonneg (c k)]
    have h2 : ∑ k ∈ Finset.range N, (if k < K₀ then c k ^ 2 else 0) = ∑ k ∈ Finset.range K₀, c k ^ 2 := by
      rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h2, hcs] at h1
    have h3 := Access.coef_sq hs hs0 hsJ hb t
    linarith
  have hknown : Known q (p j) S' := fun ξ' ζ h k hk => by
    rcases lt_max_iff.1 hk with h1 | h1
    · exact hK j j.2 ξ' ζ h k h1
    · exact hK0 ξ' ζ (fun l hl => absurd hl (Nat.not_lt_zero l)) k h1
  have hgap := hG.test (p j) (p (j + 1)) S' (hp (Nat.le_succ _)) hjN (max_le hsN hKN) hknown θ hθ A C' hA hC
  have hpart {M : ℕ} (hM : M ≤ S') (g h : ℕ → ℝ) : ∑ k ∈ Finset.range S', (if k < M then g k else 0) * h k = ∑ k ∈ Finset.range M, g k * h k := by
    simp only [ite_mul, zero_mul]
    rw [← Finset.sum_filter]; congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have e0 : ∀ i, probe j a t (gains J ξ b p i, shifts J q ξ b s i) + f i =
      ∑ k ∈ Finset.range (p j), A k * (ξ k).2 i + ∑ k ∈ Finset.range S', C' k * (√n * lft q ξ k i) := by
    intro i
    have e1 := Access.dot_blocks hp hp0 a' b (fun k => (ξ k).2 i) j.2.le
    have e2 := Access.dot_blocks hs hs0 t b (fun k => √n * lft q ξ k i) (j := j + 1) j.2
    have e3 : ∑ k ∈ Finset.range S', C' k * (√n * lft q ξ k i) =
        ∑ k ∈ Finset.range (s (j + 1)), C k * (√n * lft q ξ k i) + f i := by
      simp only [C', add_mul, Finset.sum_add_distrib]
      rw [hpart (le_max_left _ _), hpart (le_max_right _ _), hfs i]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [c]
      field_simp
    rw [e3, probe, ← e1, ← e2, ← add_assoc]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) (Finset.sum_congr rfl fun i' _ => ?_) rfl) rfl
    by_cases h1 : i'.1 < j.1
    · simp only [a', h1, if_true]; rfl
    · simp [Access.cut, h1]
  have e3 : ∀ i, early q ξ (p j) S' θ A C' i = θ + (probe j a t (gains J ξ b p i, shifts J q ξ b s i) + f i) := by
    intro i
    rw [early, e0, Fintype.card_fin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    rw [add_assoc]
    congr 2
    exact Finset.sum_congr rfl fun k _ => by ring
  have hA2 : ∀ k ∈ Finset.Ico (p j) (p (j + 1)), A k = v ⬝ᵥ b k := by
    intro k hk
    have h2 : a' j = v := by simp [a']
    rw [← h2]
    exact Access.coef_eq hp a' b hk
  have e4 : ∀ i, (∑ k ∈ Finset.Ico (p j) (p (j + 1)), A k • (ξ k).2) i = gains J ξ b p i j ⬝ᵥ v := by
    intro i
    rw [dotProduct_comm, gains, Access.dot_smul_sum]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun k hk => by rw [hA2 k hk]
  have e5 : v ⬝ᵥ (∑ k ∈ Finset.range (p (j + 1)), vecMulVec (b k) (b k) - ∑ k ∈ Finset.range (p j), vecMulVec (b k) (b k)) *ᵥ v =
      ∑ k ∈ Finset.Ico (p j) (p (j + 1)), A k ^ 2 := by
    rw [← Finset.sum_Ico_eq_sub _ (hp (Nat.le_succ _)), Access.quad_gram]
    exact Finset.sum_congr rfl fun k hk => by rw [hA2 k hk]
  have e6 : (n : ℝ)⁻¹ * ∑ i, Real.cos (θ + (probe j a t (gains J ξ b p i, shifts J q ξ b s i) + f i + gains J ξ b p i j ⬝ᵥ v)) -
      Real.exp (-(∑ k ∈ Finset.Ico (p j) (p (j + 1)), A k ^ 2) / 2) *
        ((n : ℝ)⁻¹ * ∑ i, Real.cos (θ + (probe j a t (gains J ξ b p i, shifts J q ξ b s i) + f i))) =
      (n : ℝ)⁻¹ * gap q ξ (p j) (p (j + 1)) S' θ A C' := by
    rw [gap, Finset.sum_sub_distrib, ← Finset.mul_sum, mul_sub]
    simp only [e3, e4, add_assoc]
    ring
  rw [e5, e6, abs_mul, abs_of_pos (inv_pos.2 hn'), inv_mul_le_iff₀ hn', mul_comm]
  simpa using hgap
end Output
end Multi
#print axioms Multi.output_gap
#print axioms Multi.tinted_test
