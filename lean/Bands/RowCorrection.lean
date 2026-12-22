import Bands.TameEvent

/-! Lemma 4 of the paper: correcting every row on one event. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix Module
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

lemma Tame.mono {n d : ℕ} {A : Mat n d} {L c N N' : ℝ} (h : Tame A L c N) (hN : N' ≤ N) :
    Tame A L c N' := ⟨h.upper, fun v I hI hv => h.lower v I (hI.trans hN) hv⟩

/-- The corrected frame after `k` steps for data `X`, targets `Y`, tolerance `a` and step `γ`. -/
def correct {n d r : ℕ} (X : Mat n d) (Y : Mat n r) (a γ : ℝ) (Q : Mat d r) (k : ℕ) : Mat d r :=
  patch ((√n)⁻¹ • X) ((√n)⁻¹ • Y) (a / √n) γ Q k

/-- What the correction achieves for the data `X`, simultaneously for all targets and frames:
every row error is at most `2 a` after `K (log n + 1)` steps and the frame moves by at most `C`
times the root mean square error at the start. -/
def Corrects {n d : ℕ} (X : Mat n d) (r : ℕ) (a η c₀ δ γ C K : ℝ) : Prop :=
  ∀ (Y : Mat n r) (Q : Mat d r), Frame Q →
    (∀ I : Finset (Fin n), (I.card : ℝ) ≤ η * n → ∑ i ∈ I, ∑ j, Y i j ^ 2 ≤ c₀ ^ 2 * n) →
    ‖X * Q - Y‖ ≤ δ * √n → ∀ k : ℕ, K * (Real.log n + 1) ≤ k →
      Frame (correct X Y a γ Q k) ∧ (∀ i, ‖row (X * correct X Y a γ Q k - Y) i‖ ≤ 2 * a) ∧
      ‖correct X Y a γ Q k - Q‖ ≤ C * (‖X * Q - Y‖ / √n)

/-- **Lemma 4.** The constant `c₀` depends only on `u`. -/
theorem row_correction {u : ℝ} (hu : 0 < u) : ∃ c₀ C κ : ℝ, 0 < c₀ ∧ 0 < C ∧ 0 < κ ∧
    ∀ a η : ℝ, 0 < a → 0 < η → ∃ δ γ K : ℝ, 0 < δ ∧ 0 < γ ∧ 0 < K ∧
      ∀ n d : ℕ, 0 < n → u ^ 2 / 2 * n ≤ d → d ≤ 2 * u ^ 2 * n →
        gmat (Fin n) (Fin d) {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K} ≤
          ENNReal.ofReal (2 * Real.exp (-(κ * n))) := by
  obtain ⟨L, c, η₀, κ, hc, hcL, hη₀, hκ, hev⟩ := tame_event hu
  have hL : 0 < L := hc.trans_le hcL
  refine ⟨c / 4, 16 * L / c ^ 2, κ, by positivity, by positivity, hκ, fun a η ha hη => ?_⟩
  set η' := min η η₀ with hη'
  have hη'0 : 0 < η' := lt_min hη hη₀
  set s := min (min 1 (c / 4)) (a * √η') with hs
  have hs0 : 0 < s := lt_min (lt_min one_pos (by positivity)) (by positivity)
  set γ := 1 / (2 * L + 4 * L ^ 2) with hγ
  have hγ0 : 0 < γ := by positivity
  set δ := min a (s / (1 + 16 * L ^ 2 / c ^ 2)) with hδ
  have hδ0 : 0 < δ := lt_min ha (by positivity)
  refine ⟨δ, γ, 4 / (γ * c ^ 2), hδ0, hγ0, by positivity, fun n d hn hd1 hd2 => ?_⟩
  refine (measure_mono fun X hno => ?_).trans (hev n d hn hd1 hd2)
  rw [Set.mem_ofPred_eq] at hno ⊢
  refine fun hX => hno fun r Y Q hQ hY hstart k hk => ?_
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 hn'
  have hA : Tame ((√n)⁻¹ • X) L c (η' * n) :=
    hX.mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hn'.le)
  have hscale : ∀ R : Mat d r, (√n)⁻¹ • X * R - (√n)⁻¹ • Y = (√n)⁻¹ • (X * R - Y) := by
    intro R; rw [Matrix.smul_mul, smul_sub]
  have hnorm : ∀ M : Mat n r, ‖(√(n : ℝ))⁻¹ • M‖ = ‖M‖ / √n := by
    intro M
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, div_eq_inv_mul]
  have hstart' : ‖(√n)⁻¹ • X * Q - (√n)⁻¹ • Y‖ ≤ δ := by
    rw [hscale, hnorm, div_le_iff₀ hsn]; exact hstart
  have hy : ∀ I : Finset (Fin n), (I.card : ℝ) ≤ η' * n →
      ∑ i ∈ I, ∑ j, ((√n)⁻¹ • Y) i j ^ 2 ≤ (c / 4) ^ 2 := by
    intro I hI
    have h1 := hY I (hI.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hn'.le))
    have h2 : ∑ i ∈ I, ∑ j, ((√n)⁻¹ • Y) i j ^ 2 = (n : ℝ)⁻¹ * ∑ i ∈ I, ∑ j, Y i j ^ 2 := by
      simp only [Matrix.smul_apply, smul_eq_mul, mul_pow, inv_pow, Real.sq_sqrt hn'.le,
        Finset.mul_sum]
    rw [h2, inv_mul_le_iff₀ hn']; linarith
  have hD : 0 < 1 + 16 * L ^ 2 / c ^ 2 := by positivity
  have hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1 := by
    rw [hγ, one_div, inv_mul_cancel₀ (by positivity)]
  obtain ⟨h1, h2, h3⟩ := patch_all (y := (√n)⁻¹ • Y) (Q := Q) (s := s) (c₀ := c / 4) hA hc hcL
    (τ := a / √n) (by positivity) hγ0 hγ1 hQ hy (by positivity)
    ((min_le_left _ _).trans (min_le_left _ _)) (by
      have h4 : s ^ 2 ≤ (a * √η') ^ 2 := pow_le_pow_left₀ hs0.le (min_le_right _ _) 2
      refine h4.trans (le_of_eq ?_)
      rw [mul_pow, div_pow, Real.sq_sqrt hη'0.le, Real.sq_sqrt hn'.le]; field_simp)
    (by have := (min_le_left (min 1 (c / 4)) (a * √η')).trans (min_le_right _ _); linarith)
    (by
      calc _ ≤ (1 + 16 * L ^ 2 / c ^ 2) * (s / (1 + 16 * L ^ 2 / c ^ 2)) := by
            gcongr; exact hstart'.trans (min_le_right _ _)
        _ = s := by field_simp) k
  refine ⟨h1, fun i => ?_, ?_⟩
  · have h4 := row_bound (τ := a / √n) (by positivity)
      ((√n)⁻¹ • X * correct X Y a γ Q k - (√n)⁻¹ • Y) i
    have h5 : ‖resid (a / √n) ((√n)⁻¹ • X * correct X Y a γ Q k - (√n)⁻¹ • Y)‖ ≤ a / √n := by
      refine h3.trans ?_
      have h6 : (1 - γ * c ^ 2 / 8) ^ k ≤ (√n)⁻¹ := by
        have hγc : 0 < γ * c ^ 2 := by positivity
        have h7 : γ * c ^ 2 ≤ 1 := by
          calc γ * c ^ 2 ≤ γ * (2 * L + 4 * L ^ 2) := by
                gcongr
                have : c ^ 2 ≤ L ^ 2 := by gcongr
                nlinarith
            _ ≤ 1 := hγ1
        have h8 : 1 - γ * c ^ 2 / 8 ≤ Real.exp (-(γ * c ^ 2 / 8)) := by
          have := Real.add_one_le_exp (-(γ * c ^ 2 / 8)); linarith
        refine (pow_le_pow_left₀ (by linarith) h8 k).trans ?_
        rw [← Real.exp_nat_mul]
        have h9 : (√(n : ℝ))⁻¹ = Real.exp (-(Real.log n / 2)) := by
          rw [Real.exp_neg, Real.exp_half, Real.exp_log hn']
        rw [h9, Real.exp_le_exp]
        have h10 : γ * c ^ 2 / 8 * (4 / (γ * c ^ 2) * (Real.log n + 1)) ≤ γ * c ^ 2 / 8 * k := by
          gcongr
        have h11 : γ * c ^ 2 / 8 * (4 / (γ * c ^ 2) * (Real.log n + 1)) =
            (Real.log n + 1) / 2 := by field_simp; ring
        linarith
      calc _ ≤ (√n)⁻¹ * a := by
            refine mul_le_mul h6 (hstart'.trans (min_le_left _ _)) (norm_nonneg _) (by positivity)
        _ = _ := by rw [div_eq_inv_mul]
    rw [hscale] at h4 h5
    have h6 : row ((√(n : ℝ))⁻¹ • (X * correct X Y a γ Q k - Y)) i =
        (√n)⁻¹ • row (X * correct X Y a γ Q k - Y) i := rfl
    rw [h6, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, inv_mul_le_iff₀ hsn] at h4
    refine h4.trans ?_
    calc _ ≤ √n * (a / √n + a / √n) := by gcongr
      _ = 2 * a := by field_simp; ring
  · refine h2.trans (le_of_eq ?_)
    rw [hscale, hnorm]

end Band
