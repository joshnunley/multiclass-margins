import Bands.Stable

/-! The directions which the algorithm of a plan computes change little when the matrix changes
little, as long as none of the vectors which it normalizes is short. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section length
variable {κ : Type*} [Fintype κ]

/-- Euclidean length. -/
def nm (x : κ → ℝ) : ℝ := ‖WithLp.toLp 2 x‖

lemma nm_nonneg (x : κ → ℝ) : 0 ≤ nm x := norm_nonneg _

lemma nm_sum (x : κ → ℝ) : nm x ^ 2 = ∑ i, x i ^ 2 := by
  rw [nm, EuclideanSpace.norm_sq_eq]
  exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]

lemma nm_sq (x : κ → ℝ) : nm x ^ 2 = x ⬝ᵥ x := by
  rw [nm_sum, dotProduct]; exact Finset.sum_congr rfl fun i _ => sq _

lemma nm_zero : nm (0 : κ → ℝ) = 0 := by simp [nm]

lemma nm_add_le (x y : κ → ℝ) : nm (x + y) ≤ nm x + nm y := by
  unfold nm; rw [WithLp.toLp_add]; exact norm_add_le _ _

lemma nm_smul (c : ℝ) (x : κ → ℝ) : nm (c • x) = |c| * nm x := by
  unfold nm; rw [WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma nm_neg (x : κ → ℝ) : nm (-x) = nm x := by
  rw [← neg_one_smul ℝ x, nm_smul]; simp

lemma nm_sub_le (x y : κ → ℝ) : nm (x - y) ≤ nm x + nm y := by
  rw [sub_eq_add_neg, ← nm_neg y]; exact nm_add_le _ _

lemma nm_finsum {ι : Type*} (s : Finset ι) (f : ι → κ → ℝ) :
    nm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, nm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [nm_zero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (nm_add_le _ _).trans (by gcongr)

lemma dot_le (x y : κ → ℝ) : |x ⬝ᵥ y| ≤ nm x * nm y := by
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (nm_nonneg _) (nm_nonneg _))
  rw [mul_pow, nm_sum, nm_sum, dotProduct]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

lemma nm_eq_zero {x : κ → ℝ} (h : nm x = 0) : x = 0 := by
  have := nm_sq x
  rw [h] at this
  exact dotProduct_self_eq_zero.1 (by rw [← this]; norm_num)

lemma nrm_nm (x : κ → ℝ) : nrm x = (nm x)⁻¹ • x := by
  rw [nrm, ← nm_sq, Real.sqrt_sq (nm_nonneg x)]

lemma nm_unit {x : κ → ℝ} (h : Unit0 x) : nm x ≤ 1 := by
  refine le_of_sq_le_sq ?_ zero_le_one
  rw [nm_sq, one_pow]; exact h.le_one

lemma nrm_le (x : κ → ℝ) : nm (nrm x) ≤ 1 := nm_unit (nrm_unit x)

/-- Normalizing is stable away from zero. -/
lemma nrm_near {x : κ → ℝ} (hx : 0 < nm x) (y : κ → ℝ) :
    nm (nrm x - nrm y) ≤ 2 * nm (x - y) / nm x := by
  have h1 : nrm x - nrm y = (nm x)⁻¹ • (x - y) + ((nm x)⁻¹ * (nm y - nm x)) • nrm y := by
    rcases eq_or_ne (nm y) 0 with h0 | h0
    · have hy := nm_eq_zero h0
      subst hy
      simp [nrm_nm, nm_zero]
    · rw [nrm_nm, nrm_nm, smul_sub, smul_smul]
      have e : (nm x)⁻¹ * (nm y - nm x) * (nm y)⁻¹ = (nm x)⁻¹ - (nm y)⁻¹ := by field_simp
      rw [e, sub_smul]; abel
  have h2 : |nm y - nm x| ≤ nm (x - y) := by
    unfold nm; rw [abs_sub_comm, WithLp.toLp_sub]; exact abs_norm_sub_norm_le _ _
  rw [h1]
  refine (nm_add_le _ _).trans ?_
  rw [nm_smul, nm_smul, abs_mul, abs_of_pos (inv_pos.2 hx)]
  calc (nm x)⁻¹ * nm (x - y) + (nm x)⁻¹ * |nm y - nm x| * nm (nrm y) ≤
      (nm x)⁻¹ * nm (x - y) + (nm x)⁻¹ * nm (x - y) * 1 := by
        have := nm_nonneg (x - y)
        have h3 := mul_le_mul_of_nonneg_left h2 (inv_pos.2 hx).le
        have h4 := mul_nonneg (inv_pos.2 hx).le this
        exact add_le_add le_rfl (mul_le_mul h3 (nrm_le y) (nm_nonneg _) h4)
    _ = _ := by ring

/-- Remove the components along the first `k` vectors. -/
def past (k : ℕ) (b : ℕ → κ → ℝ) (x : κ → ℝ) : κ → ℝ :=
  x - ∑ l ∈ Finset.range k, (b l ⬝ᵥ x) • b l

lemma gs_past [DecidableEq κ] (k : ℕ) (b : ℕ → κ → ℝ) (x : κ → ℝ) : gs k b x = nrm (past k b x) := by
  rw [gs, past, sub_mulVec, one_mulVec, sum_mulVec]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [vecMulVec_mulVec, op_smul_eq_smul]

lemma past_zero (k : ℕ) (b : ℕ → κ → ℝ) : past k b 0 = 0 := by simp [past]

lemma past_near {k : ℕ} {b b' : ℕ → κ → ℝ} (hb : ∀ l < k, nm (b l) ≤ 1) (hb' : ∀ l < k, nm (b' l) ≤ 1)
    (x x' : κ → ℝ) : nm (past k b x - past k b' x') ≤ (1 + k) * nm (x - x') +
      (nm x + nm x') * ∑ l ∈ Finset.range k, nm (b l - b' l) := by
  have h1 : past k b x - past k b' x' = (x - x') - ∑ l ∈ Finset.range k,
      ((b l ⬝ᵥ x) • (b l - b' l) + (b l ⬝ᵥ (x - x') + (b l - b' l) ⬝ᵥ x') • b' l) := by
    unfold past
    have h2 : ∀ l, (b l ⬝ᵥ x) • (b l - b' l) + (b l ⬝ᵥ (x - x') + (b l - b' l) ⬝ᵥ x') • b' l =
        (b l ⬝ᵥ x) • b l - (b' l ⬝ᵥ x') • b' l := by
      intro l
      rw [dotProduct_sub, sub_dotProduct, smul_sub,
        show b l ⬝ᵥ x - b l ⬝ᵥ x' + (b l ⬝ᵥ x' - b' l ⬝ᵥ x') = b l ⬝ᵥ x - b' l ⬝ᵥ x' by ring,
        sub_smul]
      abel
    simp only [h2, Finset.sum_sub_distrib]
    abel
  rw [h1]
  refine (nm_sub_le _ _).trans ?_
  have h3 : nm (∑ l ∈ Finset.range k, ((b l ⬝ᵥ x) • (b l - b' l) +
      (b l ⬝ᵥ (x - x') + (b l - b' l) ⬝ᵥ x') • b' l)) ≤
      ∑ l ∈ Finset.range k, (nm (x - x') + (nm x + nm x') * nm (b l - b' l)) := by
    refine (nm_finsum _ _).trans (Finset.sum_le_sum fun l hl => ?_)
    have hl' := Finset.mem_range.1 hl
    refine (nm_add_le _ _).trans ?_
    rw [nm_smul, nm_smul]
    have h4 := dot_le (b l) x
    have h5 := dot_le (b l) (x - x')
    have h6 := dot_le (b l - b' l) x'
    have h7 := abs_add_le (b l ⬝ᵥ (x - x')) ((b l - b' l) ⬝ᵥ x')
    have n1 := nm_nonneg x
    have n2 := nm_nonneg (x - x')
    have n3 := nm_nonneg (b l - b' l)
    have n4 := nm_nonneg (b' l)
    have n5 := nm_nonneg x'
    have h8 : |b l ⬝ᵥ x| ≤ nm x := h4.trans (mul_le_of_le_one_left n1 (hb l hl'))
    have h9 : |b l ⬝ᵥ (x - x')| ≤ nm (x - x') := h5.trans (mul_le_of_le_one_left n2 (hb l hl'))
    calc |b l ⬝ᵥ x| * nm (b l - b' l) + |b l ⬝ᵥ (x - x') + (b l - b' l) ⬝ᵥ x'| * nm (b' l) ≤
        nm x * nm (b l - b' l) + (nm (x - x') + nm (b l - b' l) * nm x') * 1 := by
          gcongr
          · linarith
          · exact hb' l hl'
      _ = _ := by ring
  refine (add_le_add le_rfl h3).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

end length

/-- One orthogonalization step, along sequences: the new unit vectors are close when the inputs are,
if the first vector is not short after the projection. -/
lemma step_near {q : ℕ → ℕ} {k : ℕ} {b b' : ℕ → ∀ t, Fin (q t) → ℝ} {x x' : ∀ t, Fin (q t) → ℝ}
    {s : ℕ → ℝ} (hs : ∀ t, 0 < s t) {B c : ℝ} (hc : 0 < c)
    (hb : ∀ l < k, ∀ t, nm (b l t) ≤ 1) (hb' : ∀ l < k, ∀ t, nm (b' l t) ≤ 1)
    (hbb : ∀ l < k, Tendsto (fun t => nm (b l t - b' l t)) atTop (𝓝 0))
    (hx : ∀ t, nm (x t) ≤ B * s t) (hx' : ∀ t, nm (x' t) ≤ B * s t)
    (hxx : Tendsto (fun t => nm (x t - x' t) / s t) atTop (𝓝 0))
    (hf : ∀ t, c * s t ≤ nm (past k (fun l => b l t) (x t))) :
    Tendsto (fun t => nm (nrm (past k (fun l => b l t) (x t)) -
      nrm (past k (fun l => b' l t) (x' t)))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun t => 2 / c * ((1 + k) * (nm (x t - x' t) / s t) +
      (B + B) * ∑ l ∈ Finset.range k, nm (b l t - b' l t))) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum (Finset.range k) fun l hl => hbb l (Finset.mem_range.1 hl)
    have h3 := ((hxx.const_mul (1 + (k : ℝ))).add (h2.const_mul (B + B))).const_mul (2 / c)
    simpa using h3
  refine squeeze_zero (fun t => nm_nonneg _) (fun t => ?_) h1
  have hst := hs t
  have hcs : 0 < c * s t := mul_pos hc hst
  have hpos := hcs.trans_le (hf t)
  refine (nrm_near hpos _).trans ?_
  have h4 := past_near (fun l hl => hb l hl t) (fun l hl => hb' l hl t) (x t) (x' t)
  have h5 : 0 ≤ ∑ l ∈ Finset.range k, nm (b l t - b' l t) :=
    Finset.sum_nonneg fun l _ => nm_nonneg _
  have h6 := nm_nonneg (past k (fun l => b l t) (x t) - past k (fun l => b' l t) (x' t))
  have h7 := hf t
  have h8 := hx t
  have h9 := hx' t
  generalize nm (past k (fun l => b l t) (x t) - past k (fun l => b' l t) (x' t)) = E at h4 h6 ⊢
  generalize nm (past k (fun l => b l t) (x t)) = N at h7 hpos ⊢
  generalize ∑ l ∈ Finset.range k, nm (b l t - b' l t) = S at h4 h5 ⊢
  generalize nm (x t - x' t) = X at h4 ⊢
  generalize nm (x t) = Y at h4 h8
  generalize nm (x' t) = Y' at h4 h9
  have h10 : E ≤ (1 + k) * X + (B * s t + B * s t) * S :=
    h4.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (add_le_add h8 h9) h5))
  calc 2 * E / N ≤ 2 * E / (c * s t) :=
        div_le_div_of_nonneg_left (by linarith) hcs h7
    _ ≤ 2 * ((1 + k) * X + (B * s t + B * s t) * S) / (c * s t) := by
        rw [div_le_div_iff_of_pos_right hcs]; linarith
    _ = _ := by field_simp

/-- The matrix and its transpose stretch vectors at most by the factor `K`. -/
structure Big {n d : ℕ} (K : ℝ) (M : Mat n d) : Prop where
  fwd : ∀ x, nm (M *ᵥ x) ≤ K * nm x
  bwd : ∀ y, nm (Mᵀ *ᵥ y) ≤ K * nm y

lemma image_near {a b : ℕ} {A A' : Matrix (Fin a) (Fin b) ℝ} {e K : ℝ}
    (h1 : ∀ x, nm ((A - A') *ᵥ x) ≤ e * nm x) (h2 : ∀ x, nm (A' *ᵥ x) ≤ K * nm x) (x x' : Fin b → ℝ) :
    nm (A *ᵥ x - A' *ᵥ x') ≤ e * nm x + K * nm (x - x') := by
  have h3 : A *ᵥ x - A' *ᵥ x' = (A - A') *ᵥ x + A' *ᵥ (x - x') := by
    rw [sub_mulVec, mulVec_sub]; abel
  rw [h3]
  exact (nm_add_le _ _).trans (add_le_add (h1 x) (h2 _))

end Band
