import Quiet
/-! Above the restricted threshold, procedures with logarithmically many products of width `r`
meet the margin on every row and are stable to noise. The labels are carried by the seed. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius RealInnerProductSpace
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Procedure Growing Narrow seeds datum)
open Access.Exposure (gmat)
open Access.Plan (meanLoss)
open Band (Mat pursue Corrects Prepares Admits row correct)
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

theorem aims_lip (t : ℝ) {n : ℕ} (ω : Fin n → 𝕌) (M M' : Mat n r) : ‖aims Δ t ω M - aims Δ t ω M'‖ ≤ ‖M - M'‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [Band.norm_sq, Band.norm_sq]
  refine Finset.sum_le_sum fun a _ => ?_
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (Δ.near_lip (t := t) (l := tint (ω a)) (toLp 2 (M a)) (toLp 2 (M' a))) 2
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq] at h1
  simp only [Real.norm_eq_abs, sq_abs] at h1
  exact h1

/-- **Every row meets the margin.** The seed of the procedure carries the labels. The success and the uniform continuity
in the data hold on the same likely sets `G k`. -/
theorem rows_meet (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t < u ^ 2) {n d : ℕ → ℕ} (hg : Growing n d u) (hd : ∀ k, r ≤ d k) :
    ∃ (K : ℝ) (m : ℕ → ℕ) (P : ∀ k, Procedure (Fin (n k) → 𝕌) (n k) (d k) r r) (G : ∀ k, Set ((Fin (n k) → 𝕌) × Mat (n k) (d k))),
      0 < K ∧ (∀ k, (m k : ℝ) ≤ K * (Real.log (n k) + 1)) ∧
      Tendsto (fun k => ((seeds (n k)).prod (gmat (Fin (n k)) (Fin (d k)))) (G k)ᶜ) atTop (𝓝 0) ∧
      (∀ k, ∀ x ∈ G k, ∀ a, (toLp 2 ((x.2 * (P k).output (m k) x.1 x.2) a) : Ev r) ∈ Δ.cone (tint (x.1 a)) t) ∧
      Band.Settled G (fun k ω X => (P k).output (m k) ω X) fun _ => 1 := by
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
  obtain ⟨L₀, c₁, κ, hc₁, hcL, hκ, hcor⟩ := Band.correction_ready hu
  obtain ⟨L₁, hL₁, hbig⟩ := Band.big_event hg hu
  obtain ⟨c₀, h0c⟩ : ∃ c₀, c₀ = c₁ / 4 := ⟨_, rfl⟩
  obtain ⟨C, h0C⟩ : ∃ C, C = 16 * L₀ / c₁ ^ 2 := ⟨_, rfl⟩
  have hc₀ : 0 < c₀ := by rw [h0c]; positivity
  obtain ⟨R, hR, hsk⟩ := sketch Δ hr Z hu hs1 (show 0 < c₀ ^ 2 / 128 by positivity)
  obtain ⟨η, hη⟩ : ∃ η, η = c₀ ^ 2 / (16 * (R ^ 2 + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : 4 * R ^ 2 * η ≤ c₀ ^ 2 / 4 := by
    rw [hη, mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [mul_nonneg (sq_nonneg c₀) (sq_nonneg R), sq_nonneg c₀]
  obtain ⟨δ, γ, K, s₁, N₁, hδ, hγ, hK, hγ1, hs₁, hsc, hprob⟩ := hcor a η ha0 hη0
  rw [← h0c, ← h0C] at hprob
  obtain ⟨ε, hε⟩ : ∃ ε, ε = min (δ ^ 2 / 8) (c₀ ^ 2 / 64) := ⟨_, rfl⟩
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : 8 * ε ≤ δ ^ 2 := by have := min_le_left (δ ^ 2 / 8) (c₀ ^ 2 / 64); rw [← hε] at this; linarith
  have hε2 : 8 * ε ≤ c₀ ^ 2 / 8 := by have := min_le_right (δ ^ 2 / 8) (c₀ ^ 2 / 64); rw [← hε] at this; linarith
  obtain ⟨m, w, p, ⟨q⟩, hp1, hp2⟩ := hsk ε hε0
  let Q (k : ℕ) : Procedure (Fin (n k) → 𝕌) (n k) (d k) r r := q.procedure (n k) (hd k)
  let L (k : ℕ) : ℕ := ⌈K * (Real.log (n k) + 1)⌉₊
  have hlog : ∀ k, 0 ≤ Real.log (n k) := fun k => Real.log_natCast_nonneg _
  let B (k : ℕ) : Set (Mat (n k) (d k)) := {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K ∧ Prepares X r a η δ L₀ c₁ N₁ s₁}
  let E₁ (k : ℕ) : Set ((Fin (n k) → 𝕌) × Mat (n k) (d k)) := {x | 8 * ε < meanLoss (lack Δ s) x.1 (x.2 * (Q k).output m x.1 x.2)}
  let E₂ (k : ℕ) : Set ((Fin (n k) → 𝕌) × Mat (n k) (d k)) := {x | 8 * (c₀ ^ 2 / 128) < meanLoss (fun _ => Band.beyond R) x.1 (x.2 * (Q k).output m x.1 x.2)}
  let E₃ (k : ℕ) : Set ((Fin (n k) → 𝕌) × Mat (n k) (d k)) := {x | ¬ Band.Firm p (min (1 / 2) (u / 4)) x.1 x.2}
  let E₄ (k : ℕ) : Set ((Fin (n k) → 𝕌) × Mat (n k) (d k)) := Set.univ ×ˢ {X | ¬ Band.Big (L₁ * √(n k)) X}
  let E₅ (k : ℕ) : Set ((Fin (n k) → 𝕌) × Mat (n k) (d k)) := Set.univ ×ˢ B k
  let G (k : ℕ) : Set ((Fin (n k) → 𝕌) × Mat (n k) (d k)) := ((((E₁ k ∪ E₂ k) ∪ E₃ k) ∪ E₄ k) ∪ E₅ k)ᶜ
  -- on these sets the targets satisfy the conditions of the correction
  have hG (k : ℕ) (x : (Fin (n k) → 𝕌) × Mat (n k) (d k)) (hx : x ∈ G k) : Band.Big (L₁ * √(n k)) x.2 ∧ Band.Firm p (min (1 / 2) (u / 4)) x.1 x.2 ∧
      (∀ r, Corrects x.2 r a η c₀ δ γ C K ∧ Prepares x.2 r a η δ L₀ c₁ N₁ s₁) ∧
      Admits η c₀ δ x.2 (aims Δ s x.1 (x.2 * (Q k).output m x.1 x.2)) ((Q k).output m x.1 x.2) := by
    simp only [G, Set.mem_compl_iff, Set.mem_union, not_or] at hx
    obtain ⟨⟨⟨⟨a1, a2⟩, a3⟩, a4⟩, a5⟩ := hx
    have a1' : meanLoss (lack Δ s) x.1 (x.2 * (Q k).output m x.1 x.2) ≤ 8 * ε := not_lt.1 a1
    have a2' : meanLoss (fun _ => Band.beyond R) x.1 (x.2 * (Q k).output m x.1 x.2) ≤ 8 * (c₀ ^ 2 / 128) := not_lt.1 a2
    have a4' : Band.Big (L₁ * √(n k)) x.2 := by
      by_contra h5; exact a4 ⟨Set.mem_univ _, h5⟩
    have a5' : ∀ r, Corrects x.2 r a η c₀ δ γ C K ∧ Prepares x.2 r a η δ L₀ c₁ N₁ s₁ := by
      by_contra h5; exact a5 ⟨Set.mem_univ _, h5⟩
    have hn' : (0:ℝ) < n k := by exact_mod_cast hg.pos k
    refine ⟨a4', not_not.1 a3, a5', fun I hI => ?_, ?_⟩
    · refine (aims_energy Δ s R (hg.pos k) x.1 _ a1' a2' I hI).trans (mul_le_mul_of_nonneg_right ?_ hn'.le)
      linarith
    · refine le_of_sq_le_sq ?_ (by positivity)
      rw [aims_dist Δ s (hg.pos k), mul_pow, Real.sq_sqrt hn'.le]
      nlinarith
  refine ⟨m + K + 1, fun k => m + L k, fun k => pursue (Q k) m (aims_meas Δ s (n k)) (a / √(n k)) γ (L k), G, by positivity, fun k => ?_, ?_, fun k x hx i => ?_, ?_⟩
  · have h1 := Nat.ceil_lt_add_one (show 0 ≤ K * (Real.log (n k) + 1) by
      have := hlog k; positivity)
    push_cast
    have h2 : (m : ℝ) ≤ m * (Real.log (n k) + 1) :=
      le_mul_of_one_le_right (Nat.cast_nonneg _) (by linarith [hlog k])
    calc (m : ℝ) + L k ≤ m * (Real.log (n k) + 1) + K * (Real.log (n k) + 1) +
          (Real.log (n k) + 1) := by linarith [hlog k, h1.le]
      _ = _ := by ring
  · -- both average losses are small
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
    have e3 := Band.firm_prob p hg hu
    have hU (k : ℕ) (A : Set (Mat (n k) (d k))) : ((seeds (n k)).prod (gmat (Fin (n k)) (Fin (d k)))) (Set.univ ×ˢ A) = gmat (Fin (n k)) (Fin (d k)) A := by
      rw [Measure.prod_prod, measure_univ, one_mul]
    have e5 : Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (B k)) atTop (𝓝 0) :=
      Band.vanish_of_exp hu hκ hg (B := fun n d => {X | ¬ ∀ r, Corrects X r a η c₀ δ γ C K ∧ Prepares X r a η δ L₀ c₁ N₁ s₁}) hprob
    have hsum := (((e1.add e2).add e3).add hbig).add e5
    simp only [add_zero] at hsum
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum (fun _ => bot_le) fun k => ?_
    simp only [G, compl_compl]
    refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add (measure_union_le _ _) le_rfl))
      (le_of_eq (hU k _)))) (le_of_eq (hU k _)))
  · obtain ⟨-, -, a3, a4⟩ := hG k x hx
    have h6 := (a3 r).1 (aims Δ s x.1 (x.2 * (Q k).output m x.1 x.2)) ((Q k).output m x.1 x.2) ((Q k).orth _) a4.1 a4.2 (L k) (Nat.le_ceil _)
    rw [Band.pursue_output]
    exact cone_slack Δ hst (Δ.near_mem (t := s) (l := tint (x.1 i)) (toLp 2 ((x.2 * (Q k).output m x.1 x.2) i))) (h6.2.1 i)
  · simp_rw [Band.pursue_output]
    have hQ : Band.Settled G (fun k ω X => (Q k).output m ω X) fun _ => 1 := by
      have h1 := Band.plan_settled p hg hu hd hL₁.le (G := G) fun k x hx => ⟨(hG k x hx).1, (hG k x hx).2.1⟩
      simpa only [Q, q.output_eq] using h1
    have hY : Band.Settled G (fun k ω X => aims Δ s ω (X * (Q k).output m ω X)) fun k => √(n k) := by
      intro e he
      obtain ⟨δ', hδ', hev⟩ := Band.rows_settled hL₁.le (fun k x hx => (hG k x hx).1) (fun k ω X => (Q k).orth _) hQ e he
      refine ⟨δ', hδ', ?_⟩
      filter_upwards [hev] with k hk ω X X' g1 g2 g3
      exact (aims_lip Δ s ω _ _).trans (hk ω X X' g1 g2 g3)
    refine Band.correct_settled (N := N₁) ha0 hc₁ hcL hγ hγ1 hs₁ hsc hg.pos (fun k ω X => (Q k).orth _) (fun k x hx => ⟨((hG k x hx).2.2.1 r).2, ?_⟩) hQ hY L
    rw [← h0c]; exact (hG k x hx).2.2.2
end Multi
#print axioms Multi.rows_meet
