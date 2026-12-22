import Bands.RowCorrection
import Mathlib.Analysis.InnerProductSpace.PiL2

/-! The correction of Lemma 4 depends continuously on the matrix, the targets and the frame. One
step has a Lipschitz bound that does not depend on the dimensions, and the movement after many
steps is small. -/

noncomputable section
namespace Band
open Matrix
open scoped Matrix.Norms.Frobenius

section Ball
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {τ : ℝ}

/-- The defining inequality of the projection on the ball. -/
lemma shrink_inner (hτ : 0 ≤ τ) (x : E) {q : E} (hq : ‖q‖ ≤ τ) :
    inner ℝ (shrink τ x) (q - (x - shrink τ x)) ≤ 0 := by
  rw [inner_sub_right]
  have h1 : inner ℝ (shrink τ x) q ≤ τ * ‖shrink τ x‖ :=
    (real_inner_le_norm _ _).trans (by rw [mul_comm]; gcongr)
  have h2 : inner ℝ (shrink τ x) (x - shrink τ x) = τ * ‖shrink τ x‖ := by
    rcases le_or_gt ‖x‖ τ with h | h
    · have h3 : shrink τ x = 0 := by
        rw [← norm_eq_zero, norm_shrink hτ, max_eq_left (by linarith)]
      rw [h3]; simp
    · have hx : 0 < ‖x‖ := hτ.trans_lt h
      have h4 : max 0 (1 - τ / ‖x‖) = 1 - τ / ‖x‖ := by
        refine max_eq_right ?_
        rw [sub_nonneg, div_le_one hx]; exact h.le
      have h5 : ‖shrink τ x‖ = ‖x‖ - τ := by
        rw [norm_shrink hτ, max_eq_right (by linarith)]
      rw [h5, shrink, h4]
      have h6 : x - (1 - τ / ‖x‖) • x = (τ / ‖x‖) • x := by module
      rw [h6, inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
      simp only [conj_trivial]
      field_simp
  linarith

/-- The residual outside a ball does not expand distances. -/
lemma shrink_dist (hτ : 0 ≤ τ) (x y : E) : ‖shrink τ x - shrink τ y‖ ≤ ‖x - y‖ := by
  set e := shrink τ x with he
  set f := shrink τ y with hf
  have h1 := shrink_inner hτ x (sub_shrink hτ y)
  have h2 := shrink_inner hτ y (sub_shrink hτ x)
  rw [← he, ← hf] at h1 h2
  have h3 : 0 ≤ inner ℝ (e - f) ((x - e) - (y - f)) := by
    have h4 : inner ℝ (e - f) ((x - e) - (y - f)) =
        -inner ℝ e ((y - f) - (x - e)) - inner ℝ f ((x - e) - (y - f)) := by
      rw [inner_sub_left, ← inner_neg_right, neg_sub]
    rw [h4]; linarith
  have h5 : x - y = (e - f) + ((x - e) - (y - f)) := by abel
  have h6 : ‖e - f‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    rw [h5, norm_add_sq_real]
    linarith [sq_nonneg ‖(x - e) - (y - f)‖]
  exact le_of_sq_le_sq h6 (norm_nonneg _)

end Ball

section steps
variable {n d r : ℕ}

lemma resid_dist {τ : ℝ} (hτ : 0 ≤ τ) (U V : Mat n r) :
    ‖resid τ U - resid τ V‖ ≤ ‖U - V‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [norm_rows, norm_rows]
  refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  have e1 : row (resid τ U - resid τ V) i = row (resid τ U) i - row (resid τ V) i := rfl
  have e2 : row (U - V) i = row U i - row V i := rfl
  rw [e1, e2, row_resid, row_resid]
  exact shrink_dist hτ _ _

lemma mul_dist {m k l : ℕ} (M M' : Mat m k) (N N' : Mat k l) :
    ‖M * N - M' * N'‖ ≤ ‖M‖ * ‖N - N'‖ + ‖M - M'‖ * ‖N'‖ := by
  have h : M * N - M' * N' = M * (N - N') + (M - M') * N' := by
    rw [Matrix.mul_sub, Matrix.sub_mul]; abel
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_mul_le' _ _) (norm_mul_le' _ _))

lemma frame_norm {Q : Mat d r} (hQ : Frame Q) : ‖Q‖ = √r := by
  have h : ‖Q‖ ^ 2 = r := by
    rw [← pairing_self, pairing_trace]
    change (gram Q).trace = _
    rw [show gram Q = 1 from hQ]; simp
  rw [← h, Real.sqrt_sq (norm_nonneg _)]

/-- The step on frames, for two frames and two directions of norm at most `L`. -/
lemma move_dist {γ L : ℝ} (hγ : 0 ≤ γ) (hL : 0 ≤ L) {Q Q' H H' : Mat d r} (hQ : Frame Q)
    (hF : Frame (move γ Q' H')) (hH : ‖H‖ ≤ L) (hH' : ‖H'‖ ≤ L) :
    ‖move γ Q H - move γ Q' H'‖ ≤ (1 + γ ^ 2 / 4 * L ^ 2) * ‖Q - Q'‖ +
      (γ + γ ^ 2 * √r * L) * ‖H - H'‖ := by
  set s := γ ^ 2 / 4 with hs
  have hs0 : 0 ≤ s := by positivity
  set W := Q * (1 - s • gram H) - γ • H with hW
  set W' := Q' * (1 - s • gram H') - γ • H' with hW'
  set N' := move γ Q' H' with hN'
  have h1 : N' * (1 + s • gram H') = W' := by
    rw [hN', move, ← hs, ← hW', Matrix.mul_assoc, denom_inv, Matrix.mul_one]
  have hK : ‖gram H - gram H'‖ ≤ 2 * L * ‖H - H'‖ := by
    refine (mul_dist Hᵀ H'ᵀ H H').trans ?_
    rw [← transpose_sub, norm_trans, norm_trans]
    calc ‖H‖ * ‖H - H'‖ + ‖H - H'‖ * ‖H'‖ ≤ L * ‖H - H'‖ + ‖H - H'‖ * L := by gcongr
      _ = _ := by ring
  have hK' : ‖gram H'‖ ≤ L ^ 2 := by
    refine (norm_mul_le' _ _).trans ?_
    rw [norm_trans, sq]; gcongr
  have h2 : move γ Q H - N' =
      (W - W' + s • (N' * (gram H' - gram H))) * (1 + s • gram H)⁻¹ := by
    have h3 : N' = N' * (1 + s • gram H) * (1 + s • gram H)⁻¹ := by
      rw [Matrix.mul_assoc, denom_inv', Matrix.mul_one]
    have h4 : W - W' + s • (N' * (gram H' - gram H)) = W - N' * (1 + s • gram H) := by
      rw [← h1]
      simp only [Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_sub]
      module
    rw [h4, Matrix.sub_mul, ← h3]
    rfl
  have h5 : ‖Q * gram H - Q' * gram H'‖ ≤ √r * (2 * L * ‖H - H'‖) + ‖Q - Q'‖ * L ^ 2 := by
    refine (mul_dist _ _ _ _).trans ?_
    rw [frame_norm hQ]; gcongr
  have h6 : ‖W - W'‖ ≤ ‖Q - Q'‖ + s * (√r * (2 * L * ‖H - H'‖) + ‖Q - Q'‖ * L ^ 2) +
      γ * ‖H - H'‖ := by
    have h7 : W - W' = (Q - Q') - s • (Q * gram H - Q' * gram H') - γ • (H - H') := by
      rw [hW, hW']
      simp only [Matrix.mul_sub, Matrix.mul_one, Matrix.mul_smul]
      module
    rw [h7]
    refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add le_rfl ?_)) ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]; gcongr
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hγ]
  rw [h2]
  refine (denom_norm γ H _).trans ((norm_add_le _ _).trans ?_)
  have h8 : ‖s • (N' * (gram H' - gram H))‖ ≤ s * (√r * (2 * L * ‖H - H'‖)) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs0]
    refine mul_le_mul_of_nonneg_left ((norm_mul_le' _ _).trans ?_) hs0
    rw [frame_norm hF, norm_sub_rev]; gcongr
  refine (add_le_add h6 h8).trans (le_of_eq ?_)
  rw [hs]; ring

/-- The Lipschitz constant of one correction. -/
def slope (L γ : ℝ) (r : ℕ) : ℝ :=
  1 + γ ^ 2 / 4 * L ^ 2 + (γ + γ ^ 2 * √r * L) *
    (L * (L + √r + 1) + 1 + √r * (√r * (L * (L + √r + 1) + 1) + L) + √r * L)

lemma slope_nonneg {L γ : ℝ} (hL : 0 ≤ L) (hγ : 0 ≤ γ) : 0 ≤ slope L γ r := by
  unfold slope; positivity

/-- **One correction is Lipschitz**, uniformly in the dimensions. -/
theorem fix_dist {A A' : Mat n d} {y y' : Mat n r} {Q Q' : Mat d r} {L β γ τ : ℝ} (hL : 0 ≤ L)
    (hγ : 0 ≤ γ) (hτ : 0 ≤ τ) (hβ : 0 ≤ β) (hA : ∀ M : Mat d r, ‖A * M‖ ≤ L * ‖M‖)
    (hAt : ∀ M : Mat n r, ‖Aᵀ * M‖ ≤ L * ‖M‖) (hAt' : ∀ M : Mat n r, ‖A'ᵀ * M‖ ≤ L * ‖M‖)
    (hB : ∀ M : Mat d r, ‖(A - A') * M‖ ≤ β * ‖M‖)
    (hBt : ∀ M : Mat n r, ‖(A - A')ᵀ * M‖ ≤ β * ‖M‖) (hQ : Frame Q) (hQ' : Frame Q')
    (he : ‖resid τ (A * Q - y)‖ ≤ 1) (he' : ‖resid τ (A' * Q' - y')‖ ≤ 1) :
    ‖fix γ Q (Aᵀ * ask τ y (A * Q)) - fix γ Q' (A'ᵀ * ask τ y' (A' * Q'))‖ ≤
      slope L γ r * (β + ‖Q - Q'‖ + ‖y - y'‖) := by
  set t := β + ‖Q - Q'‖ + ‖y - y'‖ with ht
  set e := resid τ (A * Q - y) with hee
  set e' := resid τ (A' * Q' - y') with hee'
  set G := Aᵀ * e with hG
  set G' := A'ᵀ * e' with hG'
  have n1 := norm_nonneg (Q - Q')
  have n2 := norm_nonneg (y - y')
  have ht0 : 0 ≤ t := by positivity
  have t1 : β ≤ t := by linarith
  have t2 : ‖Q - Q'‖ ≤ t := by linarith
  have t3 : ‖y - y'‖ ≤ t := by linarith
  have hr : 0 ≤ √(r : ℝ) := Real.sqrt_nonneg _
  have k1 : ‖e - e'‖ ≤ (L + √r + 1) * t := by
    refine (resid_dist hτ _ _).trans ?_
    have h1 : A * Q - y - (A' * Q' - y') = A * (Q - Q') + (A - A') * Q' - (y - y') := by
      rw [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [h1]
    calc _ ≤ ‖A * (Q - Q')‖ + ‖(A - A') * Q'‖ + ‖y - y'‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ L * t + t * √r + t := by
          refine add_le_add (add_le_add ((hA _).trans (by gcongr)) ((hB _).trans ?_)) t3
          rw [frame_norm hQ']; gcongr
      _ = _ := by ring
  have k2 : ‖G - G'‖ ≤ (L * (L + √r + 1) + 1) * t := by
    have h1 : G - G' = Aᵀ * (e - e') + (A - A')ᵀ * e' := by
      rw [hG, hG', Matrix.mul_sub, transpose_sub, Matrix.sub_mul]; abel
    rw [h1]
    calc _ ≤ L * ‖e - e'‖ + β * ‖e'‖ := (norm_add_le _ _).trans (add_le_add (hAt _) (hBt _))
      _ ≤ L * ((L + √r + 1) * t) + t * 1 := by gcongr
      _ = _ := by ring
  have gL : ‖G‖ ≤ L := (hAt _).trans (by simpa using mul_le_mul_of_nonneg_left he hL)
  have gL' : ‖G'‖ ≤ L := (hAt' _).trans (by simpa using mul_le_mul_of_nonneg_left he' hL)
  have tang : ∀ {R M : Mat d r}, Frame R → ‖tangent R M‖ ≤ ‖M‖ := by
    intro R M hR
    have h1 := congrArg trace (tangent_gram hR M)
    rw [trace_add] at h1
    have h2 : ‖tangent R M‖ ^ 2 + ‖Rᵀ * M‖ ^ 2 = ‖M‖ ^ 2 := by
      simpa only [gram, ← pairing_trace, pairing_self] using h1
    exact le_of_sq_le_sq (by linarith [sq_nonneg ‖Rᵀ * M‖]) (norm_nonneg _)
  set K := L * (L + √r + 1) + 1 with hK
  have hK0 : 0 ≤ K := by positivity
  have k3 : ‖tangent Q G - tangent Q' G'‖ ≤ (K + √r * (√r * K + L) + √r * L) * t := by
    have h1 : tangent Q G - tangent Q' G' = (G - G') - (Q * (Qᵀ * G) - Q' * (Q'ᵀ * G')) := by
      rw [tangent, tangent]; abel
    have h2 : ‖Qᵀ * G - Q'ᵀ * G'‖ ≤ (√r * K + L) * t := by
      refine (mul_dist _ _ _ _).trans ?_
      rw [← transpose_sub, norm_trans, norm_trans, frame_norm hQ]
      calc _ ≤ √r * (K * t) + t * L := by gcongr
        _ = _ := by ring
    have h3 : ‖Q'ᵀ * G'‖ ≤ √r * L := by
      refine (norm_mul_le' _ _).trans ?_
      rw [norm_trans, frame_norm hQ']; gcongr
    rw [h1]
    refine (norm_sub_le _ _).trans ?_
    calc _ ≤ K * t + (√r * ((√r * K + L) * t) + t * (√r * L)) := by
          refine add_le_add k2 ((mul_dist _ _ _ _).trans ?_)
          rw [frame_norm hQ]; gcongr
      _ = _ := by ring
  have hF : Frame (move γ Q' (tangent Q' G')) := move_frame γ hQ' (orthogonal hQ' G')
  refine (move_dist hγ hL hQ hF ((tang hQ).trans gL) ((tang hQ').trans gL')).trans ?_
  calc _ ≤ (1 + γ ^ 2 / 4 * L ^ 2) * t +
        (γ + γ ^ 2 * √r * L) * ((K + √r * (√r * K + L) + √r * L) * t) := by gcongr
    _ = _ := by rw [slope]; ring

end steps

section runs
variable {n d r : ℕ} {A A' : Mat n d} {L c N γ s c₀ τ β : ℝ} {y y' : Mat n r} {Q Q' : Mat d r}

lemma Ready.next (h : Ready A y Q L c N τ s c₀) (hc : 0 < c) (hcL : c ≤ L) (hτ : 0 < τ)
    (hγ : 0 < γ) (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1) (hc₀ : 0 ≤ c₀) (hs1 : s ≤ 1)
    (hsc : c₀ + s ≤ c / 2) (k : ℕ) :
    ‖patch A y τ γ Q (k + 1) - patch A y τ γ Q k‖ ≤
      2 * γ * L * (1 - γ * c ^ 2 / 8) ^ k := by
  have hL : 0 < L := hc.trans_le hcL
  obtain ⟨h1, h2, h3⟩ := patch_all h.tame hc hcL hτ hγ hγ1 h.frame h.small hc₀ hs1 h.count hsc
    h.start k
  set δ := ‖A * Q - y‖ with hδ
  have hδ0 : 0 ≤ δ := norm_nonneg _
  have h4 : ‖A * patch A y τ γ Q k - y‖ ≤ s := by
    have h5 : A * patch A y τ γ Q k - y = A * (patch A y τ γ Q k - Q) + (A * Q - y) := by
      rw [Matrix.mul_sub]; abel
    rw [h5]
    refine (norm_add_le _ _).trans (le_trans ?_ h.start)
    calc _ ≤ L * (16 * L / c ^ 2 * δ) + δ :=
          add_le_add ((h.tame.mul_le hL.le _).trans (mul_le_mul_of_nonneg_left h2 hL.le)) le_rfl
      _ = _ := by ring
  have h5 := (fix_step h.tame hc hcL hτ hγ hγ1 h1 h.small hc₀ h4 hs1 h.count hsc).2.2
  refine h5.trans (mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity))
  have h6 : δ ≤ 1 := by
    refine le_trans ?_ (h.start.trans hs1)
    exact le_mul_of_one_le_left hδ0 (by
      have : 0 ≤ 16 * L ^ 2 / c ^ 2 := by positivity
      linarith)
  have h7 : 0 ≤ 1 - γ * c ^ 2 / 8 := by
    have h8 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h9 : 0 ≤ γ * L := by positivity
    linarith
  exact mul_le_of_le_one_right (pow_nonneg h7 k) h6

/-- The movement after step `j` is small. -/
lemma Ready.tail (h : Ready A y Q L c N τ s c₀) (hc : 0 < c) (hcL : c ≤ L) (hτ : 0 < τ)
    (hγ : 0 < γ) (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1) (hc₀ : 0 ≤ c₀) (hs1 : s ≤ 1)
    (hsc : c₀ + s ≤ c / 2) (j i : ℕ) :
    ‖patch A y τ γ Q (j + i) - patch A y τ γ Q j‖ ≤
      16 * L / c ^ 2 * (1 - γ * c ^ 2 / 8) ^ j := by
  have hL : 0 < L := hc.trans_le hcL
  set q := 1 - γ * c ^ 2 / 8 with hq
  have h7 : 0 ≤ q := by
    have h8 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h9 : 0 ≤ γ * L := by positivity
    linarith
  have key : ‖patch A y τ γ Q (j + i) - patch A y τ γ Q j‖ ≤
      16 * L / c ^ 2 * (q ^ j - q ^ (j + i)) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have h1 := h.next hc hcL hτ hγ hγ1 hc₀ hs1 hsc (j + i)
      have h2 : patch A y τ γ Q (j + (i + 1)) - patch A y τ γ Q j =
          (patch A y τ γ Q (j + i + 1) - patch A y τ γ Q (j + i)) +
            (patch A y τ γ Q (j + i) - patch A y τ γ Q j) := by
        rw [← add_assoc]; abel
      rw [h2]
      refine (norm_add_le _ _).trans ((add_le_add h1 ih).trans (le_of_eq ?_))
      rw [← hq, ← add_assoc, pow_succ q (j + i)]
      have h3 : 2 * γ * L = 16 * L / c ^ 2 * (1 - q) := by
        rw [hq]; field_simp; ring
      rw [h3]; ring
  refine key.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  linarith [pow_nonneg h7 (j + i)]

/-- **Two runs of the correction stay close.** The first `j` steps are Lipschitz and the rest move
little. -/
theorem runs_close (h : Ready A y Q L c N τ s c₀) (h' : Ready A' y' Q' L c N τ s c₀) (hc : 0 < c)
    (hcL : c ≤ L) (hτ : 0 < τ) (hγ : 0 < γ) (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1) (hc₀ : 0 ≤ c₀)
    (hs1 : s ≤ 1) (hsc : c₀ + s ≤ c / 2) (hβ : 0 ≤ β)
    (hB : ∀ M : Mat d r, ‖(A - A') * M‖ ≤ β * ‖M‖)
    (hBt : ∀ M : Mat n r, ‖(A - A')ᵀ * M‖ ≤ β * ‖M‖) (j k : ℕ) :
    ‖patch A y τ γ Q k - patch A' y' τ γ Q' k‖ ≤
      (slope L γ r + 1) ^ j * (β + ‖Q - Q'‖ + ‖y - y'‖) +
        32 * L / c ^ 2 * (1 - γ * c ^ 2 / 8) ^ j := by
  have hL : 0 < L := hc.trans_le hcL
  have hS := slope_nonneg (r := r) hL.le hγ.le
  set t := β + ‖Q - Q'‖ + ‖y - y'‖ with ht
  have ht0 : 0 ≤ t := by positivity
  have hq0 : 0 ≤ 1 - γ * c ^ 2 / 8 := by
    have h8 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h9 : 0 ≤ γ * L := by positivity
    linarith
  have hq1 : 1 - γ * c ^ 2 / 8 ≤ 1 := by
    have : 0 ≤ γ * c ^ 2 / 8 := by positivity
    linarith
  have res : ∀ {A : Mat n d} {y : Mat n r} {Q : Mat d r}, Ready A y Q L c N τ s c₀ → ∀ i,
      Frame (patch A y τ γ Q i) ∧ ‖resid τ (A * patch A y τ γ Q i - y)‖ ≤ 1 := by
    intro A y Q h i
    obtain ⟨h1, -, h3⟩ := patch_all h.tame hc hcL hτ hγ hγ1 h.frame h.small hc₀ hs1 h.count hsc
      h.start i
    refine ⟨h1, h3.trans ?_⟩
    have h6 : ‖A * Q - y‖ ≤ 1 := by
      refine le_trans ?_ (h.start.trans hs1)
      exact le_mul_of_one_le_left (norm_nonneg _) (by
        have : 0 ≤ 16 * L ^ 2 / c ^ 2 := by positivity
        linarith)
    exact mul_le_one₀ (pow_le_one₀ hq0 hq1) (norm_nonneg _) h6
  have key : ∀ i, β + ‖patch A y τ γ Q i - patch A' y' τ γ Q' i‖ + ‖y - y'‖ ≤
      (slope L γ r + 1) ^ i * t := by
    intro i
    induction i with
    | zero => simp [patch, ht]
    | succ i ih =>
      obtain ⟨a1, a2⟩ := res h i
      obtain ⟨b1, b2⟩ := res h' i
      have h1 := fix_dist (γ := γ) hL.le hγ.le hτ.le hβ (h.tame.mul_le hL.le)
        (h.tame.trans_le hL.le) (h'.tame.trans_le hL.le) hB hBt a1 b1 a2 b2
      have h2 : ‖patch A y τ γ Q (i + 1) - patch A' y' τ γ Q' (i + 1)‖ ≤ _ := h1
      have h3 := norm_nonneg (patch A y τ γ Q i - patch A' y' τ γ Q' i)
      calc _ ≤ slope L γ r * (β + ‖patch A y τ γ Q i - patch A' y' τ γ Q' i‖ + ‖y - y'‖) +
            (β + ‖patch A y τ γ Q i - patch A' y' τ γ Q' i‖ + ‖y - y'‖) := by linarith
        _ = (slope L γ r + 1) *
            (β + ‖patch A y τ γ Q i - patch A' y' τ γ Q' i‖ + ‖y - y'‖) := by ring
        _ ≤ (slope L γ r + 1) * ((slope L γ r + 1) ^ i * t) := by gcongr
        _ = _ := by ring
  have hyn := norm_nonneg (y - y')
  rcases le_total k j with hkj | hkj
  · have h1 := key k
    have h2 : (slope L γ r + 1) ^ k * t ≤ (slope L γ r + 1) ^ j * t :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) hkj) ht0
    have h3 : 0 ≤ 32 * L / c ^ 2 * (1 - γ * c ^ 2 / 8) ^ j := by positivity
    linarith
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hkj
    have h1 := key j
    have h2 := h.tail hc hcL hτ hγ hγ1 hc₀ hs1 hsc j i
    have h3 := h'.tail hc hcL hτ hγ hγ1 hc₀ hs1 hsc j i
    have h4 : patch A y τ γ Q (j + i) - patch A' y' τ γ Q' (j + i) =
        (patch A y τ γ Q (j + i) - patch A y τ γ Q j) +
        (patch A y τ γ Q j - patch A' y' τ γ Q' j) -
        (patch A' y' τ γ Q' (j + i) - patch A' y' τ γ Q' j) := by abel
    rw [h4]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    have h5 : 32 * L / c ^ 2 * (1 - γ * c ^ 2 / 8) ^ j =
        2 * (16 * L / c ^ 2 * (1 - γ * c ^ 2 / 8) ^ j) := by ring
    rw [h5]
    linarith

end runs

end Band
