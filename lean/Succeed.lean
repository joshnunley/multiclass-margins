import Pursue
/-! Below the restricted threshold, procedures with logarithmically many products of width `r`
meet the margin on every row. The labels are carried by the seed. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Procedure Growing Narrow seeds datum)
open Access.Exposure (gmat)
open Access.Plan (meanLoss)
open Band (Mat pursue Corrects row correct)
open WithLp
variable {r : ℕ} (Δ : Simplex r)
local notation "𝕌" => unitInterval

/-- The nearest points that meet the margin, row by row. -/
def aims (t : ℝ) {n : ℕ} (ω : Fin n → 𝕌) (M : Mat n r) : Mat n r := fun a => ofLp (Δ.near t (tint (ω a)) (toLp 2 (M a)))

theorem aims_meas (t : ℝ) (n : ℕ) : Measurable fun x : (Fin n → 𝕌) × Mat n r => aims Δ t x.1 x.2 := by
  refine measurable_pi_iff.2 fun a => ?_
  have h1 : Measurable fun p : 𝕌 × (Fin r → ℝ) => ofLp (Δ.near t (tint p.1) (toLp 2 p.2)) :=
    pick_meas (f := fun l x => ofLp (Δ.near t l (toLp 2 x))) fun _ =>
      ((PiLp.continuous_ofLp 2 _).comp (Δ.near_cont.comp (PiLp.continuous_toLp 2 _))).measurable
  have h2 : Measurable fun x : (Fin n → 𝕌) × Mat n r => (x.1 a, x.2 a) :=
    ((measurable_pi_apply a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
  exact h1.comp h2

theorem aims_row (t : ℝ) {n : ℕ} (ω : Fin n → 𝕌) (M : Mat n r) (a : Fin n) : ∑ j, (M a j - aims Δ t ω M a j) ^ 2 = lack Δ t (ω a) (M a) := by
  rw [lack, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : aims Δ t ω M a j = M a j + Δ.push t (tint (ω a)) (toLp 2 (M a)) j := rfl
  rw [h, Real.norm_eq_abs, sq_abs]; ring

theorem aims_dist (t : ℝ) {n : ℕ} (hn : 0 < n) (ω : Fin n → 𝕌) (M : Mat n r) : ‖M - aims Δ t ω M‖ ^ 2 = n * meanLoss (lack Δ t) ω M := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [Band.norm_sq, meanLoss, ← mul_assoc, mul_inv_cancel₀ hn'.ne', one_mul]
  exact Finset.sum_congr rfl fun a _ => by rw [← aims_row]; rfl

/-- The targets have small energy on small sets of rows. -/
theorem aims_energy (t R : ℝ) {n : ℕ} (hn : 0 < n) (ω : Fin n → 𝕌) (M : Mat n r) {η b c : ℝ}
    (h1 : meanLoss (lack Δ t) ω M ≤ b) (h2 : meanLoss (fun _ => Band.beyond R) ω M ≤ c) (I : Finset (Fin n)) (hI : (I.card : ℝ) ≤ η * n) :
    ∑ i ∈ I, ∑ j, aims Δ t ω M i j ^ 2 ≤ (4 * R ^ 2 * η + 4 * c + 2 * b) * n := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [meanLoss, inv_mul_le_iff₀ hn'] at h1 h2
  have h3 (i : Fin n) : ∑ j, aims Δ t ω M i j ^ 2 ≤ 4 * R ^ 2 + 4 * Band.beyond R (M i) + 2 * lack Δ t (ω i) (M i) := by
    have h4 := Band.dot_le_beyond R (M i)
    have h5 : ∑ j, aims Δ t ω M i j ^ 2 ≤ 2 * (M i ⬝ᵥ M i) + 2 * lack Δ t (ω i) (M i) := by
      rw [← aims_row, dotProduct, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun j _ => by nlinarith [sq_nonneg (2 * M i j - aims Δ t ω M i j)]
    linarith
  have h6 : ∑ i ∈ I, Band.beyond R (M i) ≤ ∑ i, Band.beyond R (M i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => Band.beyond_nonneg _ _
  have h7 : ∑ i ∈ I, lack Δ t (ω i) (M i) ≤ ∑ i, lack Δ t (ω i) (M i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => lack_nonneg Δ _ _ _
  refine (Finset.sum_le_sum fun i _ => h3 i).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
  have h8 := mul_le_mul_of_nonneg_right hI (show 0 ≤ 4 * R ^ 2 by positivity)
  linarith

theorem cone_slack {l : Fin (r + 1)} {s t a : ℝ} (hst : t + 2 * a * √2 ≤ s) {x y : Ev r} (hy : y ∈ Δ.cone l s) (h : ‖x - y‖ ≤ 2 * a) : x ∈ Δ.cone l t := fun j hj => by
  have h1 := hy j hj
  have h2 := abs_real_inner_le_norm (x - y) (Δ.dir l j)
  rw [Δ.dir_norm hj, inner_sub_left] at h2
  have h3 := (abs_le.mp h2).1
  have h4 := mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg 2)
  linarith

/-- **Every row meets the margin.** The seed of the procedure carries the labels. -/
theorem rows_meet (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t < u ^ 2) {n d : ℕ → ℕ} (hg : Growing n d u) (hd : ∀ k, r ≤ d k) :
    ∃ (K : ℝ) (m : ℕ → ℕ) (P : ∀ k, Procedure (Fin (n k) → 𝕌) (n k) (d k) r r), 0 < K ∧ (∀ k, (m k : ℝ) ≤ K * (Real.log (n k) + 1)) ∧
      Tendsto (fun k => ((seeds (n k)).prod (gmat (Fin (n k)) (Fin (d k))))
        {x | ¬ ∀ a, (toLp 2 ((x.2 * (P k).output (m k) x.1 x.2) a) : Ev r) ∈ Δ.cone (tint (x.1 a)) t}) atTop (𝓝 0) := by
  -- a slightly larger margin
  obtain ⟨s, hs, hs1⟩ : ∃ s, t < s ∧ deltaRes Δ hr Z s < u ^ 2 := by
    have h1 : ∀ᶠ s in 𝓝[>] t, deltaRes Δ hr Z s < u ^ 2 :=
      nhdsWithin_le_nhds ((deltaRes_curve Δ hr Z).1.continuousAt.eventually (gt_mem_nhds h))
    obtain ⟨s, a, b⟩ := (h1.and self_mem_nhdsWithin).exists
    exact ⟨s, b, a⟩
  obtain ⟨a, ha⟩ : ∃ a, a = (s - t) / (2 * √2) := ⟨_, rfl⟩
  have h2 : 0 < √(2:ℝ) := Real.sqrt_pos.2 two_pos
  have ha0 : 0 < a := by rw [ha]; exact div_pos (by linarith) (by positivity)
  have hst : t + 2 * a * √2 ≤ s := le_of_eq (by rw [ha]; field_simp; ring)
  obtain ⟨c₀, C, κ, hc₀, hC, hκ, hcor⟩ := Band.row_correction hu
  obtain ⟨R, hR, hsk⟩ := sketch Δ hr Z hu hs1 (show 0 < c₀ ^ 2 / 128 by positivity)
  obtain ⟨η, hη⟩ : ∃ η, η = c₀ ^ 2 / (16 * (R ^ 2 + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : 4 * R ^ 2 * η ≤ c₀ ^ 2 / 4 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (sq_nonneg c₀) (sq_nonneg R), sq_nonneg c₀]
  obtain ⟨δ, γ, K, hδ, hγ, hK, hprob⟩ := hcor a η ha0 hη0
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (δ ^ 2 / 8) (c₀ ^ 2 / 64) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : 8 * ε ≤ δ ^ 2 := by have := min_le_left (δ ^ 2 / 8) (c₀ ^ 2 / 64); rw [← hε] at this; linarith
  have hε2 : 8 * ε ≤ c₀ ^ 2 / 8 := by have := min_le_right (δ ^ 2 / 8) (c₀ ^ 2 / 64); rw [← hε] at this; linarith
  obtain ⟨m, w, p, ⟨q⟩, hp1, hp2⟩ := hsk ε hε0
  let Q (k : ℕ) : Procedure (Fin (n k) → 𝕌) (n k) (d k) r r := q.procedure (n k) (hd k)
  let L (k : ℕ) : ℕ := ⌈K * (Real.log (n k) + 1)⌉₊
  have hlog : ∀ k, 0 ≤ Real.log (n k) := fun k => Real.log_natCast_nonneg _
  refine ⟨m + K + 1, fun k => m + L k, fun k => pursue (Q k) m (aims_meas Δ s (n k)) (a / √(n k)) γ (L k), by positivity, fun k => ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ K * (Real.log (n k) + 1) by
      have := hlog k; positivity)
    push_cast
    have h2 : (m : ℝ) ≤ m * (Real.log (n k) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hlog k])
    calc (m : ℝ) + L k ≤ m * (Real.log (n k) + 1) + K * (Real.log (n k) + 1) +
          (Real.log (n k) + 1) := by linarith [hlog k, h1.le]
      _ = _ := by ring
  -- both average losses are small
  have hsmall (f : 𝕌 → (Fin r → ℝ) → ℝ) (hf : Measurable fun q : 𝕌 × (Fin r → ℝ) => f q.1 q.2) (h0 : ∀ s x, 0 ≤ f s x)
      (h2 : ∀ s x y, f s x ≤ 2 * f s y + 2 * ((x - y) ⬝ᵥ (x - y))) {b : ℝ} (hb : 0 < b)
      (h3 : ∫⁻ x, ENNReal.ofReal (f x.1 (p.row u x)) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal b) :
      Tendsto (fun k => ((seeds (n k)).prod (gmat (Fin (n k)) (Fin (d k)))) {x | 8 * b < meanLoss f x.1 (x.2 * (Q k).output m x.1 x.2)}) atTop (𝓝 0) := by
    rw [ENNReal.tendsto_nhds_zero]
    intro e he
    obtain ⟨e', he', he1⟩ : ∃ e' : ℝ, 0 < e' ∧ ENNReal.ofReal e' ≤ e := by
      rcases eq_or_ne e ⊤ with rfl | h
      · exact ⟨1, one_pos, le_top⟩
      · exact ⟨e.toReal, ENNReal.toReal_pos he.ne' h, ENNReal.ofReal_toReal_le⟩
    obtain ⟨κ', hκ', D₀, h4⟩ := p.loss_small u hf h0 h2 hb h3 he'
    filter_upwards [hg.eventually hκ' D₀] with k hk
    refine le_trans (le_of_eq ?_) ((h4 (n k) (d k) (hg.pos k) hk.1 hk.2 (hd k)).trans he1)
    simp only [Q, q.output_eq]
  have e1 := hsmall (lack Δ s) (lack_meas Δ s) (lack_nonneg Δ s) (lack_near Δ s) hε0 hp1
  have e2 := hsmall (fun _ => Band.beyond R) ((Band.measurable_beyond R).comp measurable_snd) (fun _ => Band.beyond_nonneg R) (fun _ => Band.beyond_le R)
    (show 0 < c₀ ^ 2 / 128 by positivity) hp2
  have e3 : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K}) atTop (𝓝 0) :=
    Band.vanish_of_exp hu hκ hg (B := fun n d => {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K}) hprob
  have hsum := (e1.add e2).add e3
  rw [add_zero, add_zero] at hsum
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) fun k => ?_
  have e4 : ((seeds (n k)).prod (gmat (Fin (n k)) (Fin (d k)))) (Set.univ ×ˢ {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K}) =
      gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K} := by rw [Measure.prod_prod, measure_univ, one_mul]
  show _ ≤ _ + gmat (Fin (n k)) (Fin (d k)) {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K}
  rw [← e4]
  refine (measure_mono fun x hx => ?_).trans ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
  by_contra hno
  simp only [Set.mem_union, not_or] at hno
  obtain ⟨⟨a1, a2⟩, a3⟩ := hno
  have a1' : meanLoss (lack Δ s) x.1 (x.2 * (Q k).output m x.1 x.2) ≤ 8 * ε := not_lt.1 a1
  have a2' : meanLoss (fun _ => Band.beyond R) x.1 (x.2 * (Q k).output m x.1 x.2) ≤ 8 * (c₀ ^ 2 / 128) := not_lt.1 a2
  have a3' : ∀ r, Corrects x.2 r a η c₀ δ γ C K := by
    by_contra h5; exact a3 ⟨Set.mem_univ _, h5⟩
  have hn' : (0:ℝ) < n k := by exact_mod_cast hg.pos k
  refine hx fun i => ?_
  set M := x.2 * (Q k).output m x.1 x.2 with hM
  have h5 : ‖M - aims Δ s x.1 M‖ ≤ δ * √(n k) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [aims_dist Δ s (hg.pos k), mul_pow, Real.sq_sqrt hn'.le]
    nlinarith
  have h6 := a3' r (aims Δ s x.1 M) ((Q k).output m x.1 x.2) ((Q k).orth _) (fun I hI => by
    refine (aims_energy Δ s R (hg.pos k) x.1 M a1' a2' I hI).trans (mul_le_mul_of_nonneg_right ?_ hn'.le)
    linarith) h5 (L k) (Nat.le_ceil _)
  rw [Band.pursue_output]
  exact cone_slack Δ hst (Δ.near_mem (t := s) (l := tint (x.1 i)) (toLp 2 (M i))) (h6.2.1 i)
end Multi
#print axioms Multi.rows_meet
