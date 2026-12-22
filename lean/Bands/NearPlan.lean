import Bands.Nudge

/-! The frames which the algorithm of a plan returns for two nearby matrices are close. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

variable {r m w : ℕ} (p : Plan r m w) {n d : ℕ}

/-- The vector which is orthogonalized for left direction `k`. -/
def rawL (ω : Fin n → unitInterval) (M : Mat n d) (k : ℕ) : Fin n → ℝ :=
  p.rows ω (fun l => M *ᵥ (p.dirs ω M l).2 - √d • (p.dirs ω M l).1) k

/-- The vector which is orthogonalized for right direction `k`. -/
def rawR (ω : Fin n → unitInterval) (M : Mat n d) (k : ℕ) : Fin d → ℝ :=
  Mᵀ *ᵥ (p.dirs ω M k).1

/-- No vector which the algorithm normalizes is short, and it finds a frame. -/
structure Firm (c : ℝ) (ω : Fin n → unitInterval) (M : Mat n d) : Prop where
  left : ∀ k < (m + 1) * w, w ≤ k → p.φ k ≠ 0 →
    c * √n ≤ nm (past k (fun l => (p.dirs ω M l).1) (rawL p ω M k))
  right : ∀ k < (m + 1) * w, w ≤ k → p.φ k ≠ 0 →
    c * √n ≤ nm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k))
  whole : (p.combine fun k => (p.dirs ω M k).2)ᵀ * (p.combine fun k => (p.dirs ω M k).2) = 1

lemma left_eq (ω : Fin n → unitInterval) (M : Mat n d) {k : ℕ} (hk : w ≤ k) :
    (p.dirs ω M k).1 = nrm (past k (fun l => (p.dirs ω M l).1) (rawL p ω M k)) := by
  rw [p.dirs_left, if_neg (by omega), gs_past]; rfl

lemma right_eq (ω : Fin n → unitInterval) (M : Mat n d) {k : ℕ} (hk : w ≤ k) :
    (p.dirs ω M k).2 = nrm (past k (fun l => (p.dirs ω M l).2) (rawR p ω M k)) := by
  rw [p.dirs_right, if_neg (by omega), gs_past]; rfl

lemma left_le (ω : Fin n → unitInterval) (M : Mat n d) (k : ℕ) : nm (p.dirs ω M k).1 ≤ 1 := by
  by_cases hk : k < w
  · rw [p.dirs_left, if_pos hk, nm_zero]; exact zero_le_one
  · rw [left_eq p ω M (by omega)]; exact nrm_le _

lemma right_le (ω : Fin n → unitInterval) (M : Mat n d) (k : ℕ) : nm (p.dirs ω M k).2 ≤ 1 := by
  rw [p.dirs_right, gs_past]; exact nrm_le _

/-- The first directions do not depend on the matrix. -/
lemma dirs_first (ω : Fin n → unitInterval) (M M' : Mat n d) {k : ℕ} (hk : k < w) :
    p.dirs ω M k = p.dirs ω M' k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    refine Prod.ext ?_ ?_
    · rw [p.dirs_left, p.dirs_left, if_pos hk, if_pos hk]
    · rw [p.dirs_right, p.dirs_right, if_pos hk, if_pos hk]
      exact gs_congr (fun l hl => by rw [ih l hl (hl.trans hk)]) _

/-- Unused directions vanish. -/
lemma dirs_idle (ω : Fin n → unitInterval) (M : Mat n d) {k : ℕ} (hk : w ≤ k) (h : p.φ k = 0) :
    p.dirs ω M k = 0 := by
  have h1 : rawL p ω M k = 0 := by funext a; simp [rawL, Plan.rows, h]
  have h2 : (p.dirs ω M k).1 = 0 := by
    rw [left_eq p ω M hk, h1, past_zero]; simp [nrm]
  refine Prod.ext h2 ?_
  rw [right_eq p ω M hk, rawR, h2, mulVec_zero, past_zero]; simp [nrm]

lemma rows_le {k : ℕ} {B : ℝ} (hB : ∀ x, |p.φ k x| ≤ B) (ω : Fin n → unitInterval)
    (g : ℕ → Fin n → ℝ) : nm (p.rows ω g k) ≤ B * √n := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB (0, 0))
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [nm_sum, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
  calc ∑ i, p.rows ω g k i ^ 2 ≤ ∑ _i : Fin n, B ^ 2 := Finset.sum_le_sum fun i _ => by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hB _) 2
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- The row functions change little in mean square when their arguments do. -/
lemma rows_change (k : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C, 0 ≤ C ∧ ∀ (n : ℕ) (ω : Fin n → unitInterval)
    (g g' : ℕ → Fin n → ℝ), nm (p.rows ω g k - p.rows ω g' k) ^ 2 ≤
      n * ε + C * ∑ l ∈ Finset.range k, nm (g l - g' l) ^ 2 := by
  obtain ⟨M, hM⟩ := p.bdd k
  obtain ⟨C, hC, h⟩ := uniform_sq (p.cont k) hM hε
  refine ⟨C, hC, fun n ω g g' => ?_⟩
  have h1 : ∀ a : Fin n, (p.rows ω g k - p.rows ω g' k) a ^ 2 ≤
      ε + C * ∑ l ∈ Finset.range k, (g l a - g' l a) ^ 2 := by
    intro a
    refine (h (ω a) _ _).trans ?_
    gcongr
    calc ∑ l : Fin ((m + 1) * w), (trim (k / w * w) (fun l => g l a) l -
          trim (k / w * w) (fun l => g' l a) l) ^ 2 ≤
        ∑ l : Fin ((m + 1) * w), (if l.1 < k then (g l a - g' l a) ^ 2 else 0) := by
          refine Finset.sum_le_sum fun l _ => ?_
          unfold trim
          have := Nat.div_mul_le_self k w
          split_ifs with h1 h2
          · exact le_rfl
          · omega
          · rw [sub_self, zero_pow two_ne_zero]; exact sq_nonneg _
          · simp
      _ = ∑ l ∈ Finset.range ((m + 1) * w), (if l < k then (g l a - g' l a) ^ 2 else 0) :=
          (Finset.sum_range fun l => if l < k then (g l a - g' l a) ^ 2 else 0).symm
      _ = ∑ l ∈ (Finset.range ((m + 1) * w)).filter (· < k), (g l a - g' l a) ^ 2 :=
          (Finset.sum_filter _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
          (fun l hl => Finset.mem_range.2 (Finset.mem_filter.1 hl).2) fun l _ _ => sq_nonneg _
  rw [nm_sum]
  refine (Finset.sum_le_sum fun a _ => h1 a).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    ← Finset.mul_sum, Finset.sum_comm]
  congr 2
  exact Finset.sum_congr rfl fun l _ => by rw [nm_sum]; rfl

section sequences
variable {n d : ℕ → ℕ} {ω : ∀ t, Fin (n t) → unitInterval} {M M' : ∀ t, Mat (n t) (d t)}
  {L D c : ℝ} {e : ℕ → ℝ}

/-- Along sequences of matrices whose distance is negligible, the directions are close. -/
theorem dirs_near (hn : ∀ t, 0 < n t) (hd : ∀ t, √(d t) ≤ D * √(n t)) (hL : 0 ≤ L)
    (hM : ∀ t, Big (L * √(n t)) (M t)) (hM' : ∀ t, Big (L * √(n t)) (M' t))
    (he : Tendsto e atTop (𝓝 0)) (he0 : ∀ t, 0 ≤ e t)
    (hclose : ∀ t, Big (e t * √(n t)) (M t - M' t)) (hc : 0 < c)
    (hf : ∀ t, Firm p c (ω t) (M t)) (k : ℕ) (hk : k < (m + 1) * w) :
    Tendsto (fun t => nm ((p.dirs (ω t) (M t) k).1 - (p.dirs (ω t) (M' t) k).1)) atTop (𝓝 0) ∧
      Tendsto (fun t => nm ((p.dirs (ω t) (M t) k).2 - (p.dirs (ω t) (M' t) k).2)) atTop (𝓝 0) := by
  have hs : ∀ t, 0 < √(n t : ℝ) := fun t => Real.sqrt_pos.2 (by exact_mod_cast hn t)
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hw : k < w
    · have h1 : ∀ t, p.dirs (ω t) (M t) k = p.dirs (ω t) (M' t) k := fun t =>
        dirs_first p _ _ _ hw
      simp only [h1, sub_self, nm_zero]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    rw [not_lt] at hw
    by_cases h0 : p.φ k = 0
    · simp only [dirs_idle p _ _ hw h0, Prod.fst_zero, Prod.snd_zero, sub_self, nm_zero]
      exact ⟨tendsto_const_nhds, tendsto_const_nhds⟩
    -- the noise found before
    have hg : ∀ l < k, Tendsto (fun t => nm ((M t *ᵥ (p.dirs (ω t) (M t) l).2 -
        √(d t) • (p.dirs (ω t) (M t) l).1) - (M' t *ᵥ (p.dirs (ω t) (M' t) l).2 -
          √(d t) • (p.dirs (ω t) (M' t) l).1)) / √(n t)) atTop (𝓝 0) := by
      intro l hl
      obtain ⟨i1, i2⟩ := ih l hl (hl.trans hk)
      have h1 := (he.add (i2.const_mul L)).add (i1.const_mul D)
      simp only [mul_zero, add_zero] at h1
      refine squeeze_zero (fun t => div_nonneg (nm_nonneg _) (hs t).le) (fun t => ?_) h1
      rw [div_le_iff₀ (hs t)]
      set v := (p.dirs (ω t) (M t) l).2
      set v' := (p.dirs (ω t) (M' t) l).2
      set b := (p.dirs (ω t) (M t) l).1
      set b' := (p.dirs (ω t) (M' t) l).1
      have h2 : (M t *ᵥ v - √(d t) • b) - (M' t *ᵥ v' - √(d t) • b') =
          (M t *ᵥ v - M' t *ᵥ v') - √(d t) • (b - b') := by rw [smul_sub]; abel
      rw [h2]
      refine (nm_sub_le _ _).trans ?_
      rw [nm_smul, abs_of_nonneg (Real.sqrt_nonneg _)]
      have h3 := image_near (hclose t).fwd (hM' t).fwd v v'
      have h4 : nm v ≤ 1 := right_le p _ _ _
      have h5 := mul_le_mul_of_nonneg_left h4 (mul_nonneg (he0 t) (hs t).le)
      have h6 := mul_le_mul_of_nonneg_right (hd t) (nm_nonneg (b - b'))
      calc _ ≤ (e t * √(n t) * 1 + L * √(n t) * nm (v - v')) + D * √(n t) * nm (b - b') := by
            linarith
        _ = _ := by ring
    obtain ⟨B, hB⟩ := p.bdd k
    -- the row functions
    have hr : Tendsto (fun t => nm (rawL p (ω t) (M t) k - rawL p (ω t) (M' t) k) / √(n t))
        atTop (𝓝 0) := by
      refine Metric.tendsto_atTop'.2 fun ε hε => ?_
      obtain ⟨C, hC, h1⟩ := rows_change p k (show 0 < ε ^ 2 / 2 by positivity)
      have h2 := ((tendsto_finsetSum (Finset.range k) fun l hl =>
        (hg l (Finset.mem_range.1 hl)).pow 2).const_mul C)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero,
        mul_zero] at h2
      obtain ⟨t₀, ht₀⟩ := eventually_atTop.1
        (h2.eventually_lt_const (show 0 < ε ^ 2 / 2 by positivity))
      refine ⟨t₀, fun t ht => ?_⟩
      have h3 := ht₀ t ht.le
      have h4 := h1 (n t) (ω t) (fun l => M t *ᵥ (p.dirs (ω t) (M t) l).2 -
        √(d t) • (p.dirs (ω t) (M t) l).1) (fun l => M' t *ᵥ (p.dirs (ω t) (M' t) l).2 -
          √(d t) • (p.dirs (ω t) (M' t) l).1)
      have hn' : (0 : ℝ) < n t := by exact_mod_cast hn t
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (nm_nonneg _) (hs t).le)]
      refine lt_of_pow_lt_pow_left₀ 2 hε.le ?_
      rw [div_pow, Real.sq_sqrt hn'.le, div_lt_iff₀ hn']
      refine h4.trans_lt ?_
      simp only [div_pow, Real.sq_sqrt hn'.le, ← Finset.sum_div] at h3
      rw [← mul_div_assoc, div_lt_iff₀ hn'] at h3
      linarith
    have hL1 : Tendsto (fun t => nm ((p.dirs (ω t) (M t) k).1 - (p.dirs (ω t) (M' t) k).1))
        atTop (𝓝 0) := by
      have h1 := step_near (k := k) (b := fun l t => (p.dirs (ω t) (M t) l).1)
        (b' := fun l t => (p.dirs (ω t) (M' t) l).1) (x := fun t => rawL p (ω t) (M t) k)
        (x' := fun t => rawL p (ω t) (M' t) k) hs hc (fun l _ t => left_le p _ _ _)
        (fun l _ t => left_le p _ _ _) (fun l hl => (ih l hl (hl.trans hk)).1)
        (fun t => rows_le p hB _ _) (fun t => rows_le p hB _ _) hr
        fun t => (hf t).left k hk hw h0
      refine h1.congr fun t => ?_
      rw [← left_eq p _ _ hw, ← left_eq p _ _ hw]
    refine ⟨hL1, ?_⟩
    have hz : ∀ (M : ∀ t, Mat (n t) (d t)), (∀ t, Big (L * √(n t)) (M t)) → ∀ t,
        nm (rawR p (ω t) (M t) k) ≤ L * √(n t) := fun M hM t => by
      refine ((hM t).bwd _).trans (mul_le_of_le_one_right (mul_nonneg hL (hs t).le) ?_)
      exact left_le p _ _ _
    have hq : Tendsto (fun t => nm (rawR p (ω t) (M t) k - rawR p (ω t) (M' t) k) / √(n t))
        atTop (𝓝 0) := by
      have h1 := he.add (hL1.const_mul L)
      simp only [mul_zero, add_zero] at h1
      refine squeeze_zero (fun t => div_nonneg (nm_nonneg _) (hs t).le) (fun t => ?_) h1
      rw [div_le_iff₀ (hs t)]
      have h3 := image_near (A := (M t)ᵀ) (A' := (M' t)ᵀ) (hclose t).bwd (hM' t).bwd
        (p.dirs (ω t) (M t) k).1 (p.dirs (ω t) (M' t) k).1
      have h5 := mul_le_mul_of_nonneg_left (left_le p (ω t) (M t) k)
        (mul_nonneg (he0 t) (hs t).le)
      refine h3.trans ?_
      calc _ ≤ e t * √(n t) * 1 + L * √(n t) *
            nm ((p.dirs (ω t) (M t) k).1 - (p.dirs (ω t) (M' t) k).1) := by linarith
        _ = _ := by ring
    have h1 := step_near (k := k) (b := fun l t => (p.dirs (ω t) (M t) l).2)
      (b' := fun l t => (p.dirs (ω t) (M' t) l).2) (x := fun t => rawR p (ω t) (M t) k)
      (x' := fun t => rawR p (ω t) (M' t) k) hs hc (fun l _ t => right_le p _ _ _)
      (fun l _ t => right_le p _ _ _) (fun l hl => (ih l hl (hl.trans hk)).2)
      (hz M hM) (hz M' hM') hq fun t => (hf t).right k hk hw h0
    refine h1.congr fun t => ?_
    rw [← right_eq p _ _ hw, ← right_eq p _ _ hw]

end sequences

lemma combine_near (v v' : ℕ → Fin d → ℝ) : ‖p.combine v - p.combine v'‖ ≤
    ∑ k ∈ Finset.range ((m + 1) * w), nm (v k - v' k) * nm (p.c k) := by
  have h1 : p.combine v - p.combine v' = ∑ k ∈ Finset.range ((m + 1) * w),
      vecMulVec (v k - v' k) (p.c k) := by
    ext a s
    rw [Matrix.sub_apply, Matrix.sum_apply]
    simp only [Plan.combine, vecMulVec_apply, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  rw [h1]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => le_of_eq ?_)
  have h2 : ‖vecMulVec (v k - v' k) (p.c k)‖ ^ 2 = (nm (v k - v' k) * nm (p.c k)) ^ 2 := by
    rw [norm_sq, mul_pow, nm_sum, nm_sum, Finset.sum_mul_sum]
    simp only [vecMulVec_apply, mul_pow]
  exact (pow_left_inj₀ (norm_nonneg _) (mul_nonneg (nm_nonneg _) (nm_nonneg _)) two_ne_zero).1 h2

/-- **The algorithm of a plan is continuous**, uniformly in the size of the matrix, on matrices of
bounded norm for which it does not normalize a short vector. -/
theorem finish_near {L D c : ℝ} (hL : 0 ≤ L) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ n d : ℕ, 0 < n → √d ≤ D * √n → ∀ (ω : Fin n → unitInterval) (M M' : Mat n d),
      Big (L * √n) M → Big (L * √n) M' → Big (δ * √n) (M - M') → Firm p c ω M → Firm p c ω M' →
        ‖(p.finish fun k => (p.dirs ω M k).2) - p.finish fun k => (p.dirs ω M' k).2‖ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have h0 : ∀ t : ℕ, 0 < 1 / ((t : ℝ) + 1) := fun t => by positivity
  choose n d hn hd ω M M' h1 h2 h3 h4 h5 h6 using fun t : ℕ => hcon _ (h0 t)
  have hlim := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have h7 := fun k hk => (dirs_near p hn hd hL h1 h2 hlim (fun t => (h0 t).le) h3 hc h4 k hk).2
  have h8 := tendsto_finsetSum (Finset.range ((m + 1) * w)) fun k hk =>
    (h7 k (Finset.mem_range.1 hk)).mul_const (nm (p.c k))
  simp only [zero_mul, Finset.sum_const_zero] at h8
  obtain ⟨t, ht⟩ := (h8.eventually_lt_const hε).exists
  refine absurd (h6 t) (not_lt.2 (le_trans ?_ ht.le))
  rw [Plan.finish, Plan.finish, if_pos (h4 t).whole, if_pos (h5 t).whole]
  exact combine_near p _ _

end Band
