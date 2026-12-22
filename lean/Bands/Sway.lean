import Bands.PlanSeeds
import Bands.StableBand

/-! Maps which are continuous on likely events, uniformly in the size, are stable in probability. The
algorithm of a plan with suitable fixed seeds is such a map. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

section norm
variable {n d : ℕ}

lemma big_tame {L c N : ℝ} (hL : 0 ≤ L) (hn : 0 < n) {X : Mat n d}
    (h : Tame ((√n)⁻¹ • X) L c N) : Big (L * √n) X := by
  have hs : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have h1 : ∀ x, nm (X *ᵥ x) ≤ L * √n * nm x := by
    intro x
    have h2 := h.upper x
    rw [← nm_sum, ← nm_sum, ← mul_pow] at h2
    have h3 := le_of_sq_le_sq h2 (mul_nonneg hL (nm_nonneg x))
    rw [smul_mulVec, nm_smul, abs_of_pos (inv_pos.2 hs), inv_mul_le_iff₀ hs] at h3
    linarith
  refine ⟨h1, fun y => ?_⟩
  rcases (nm_nonneg (Xᵀ *ᵥ y)).eq_or_lt with h2 | h2
  · rw [← h2]; exact mul_nonneg (by positivity) (nm_nonneg y)
  refine le_of_mul_le_mul_right ?_ h2
  calc nm (Xᵀ *ᵥ y) * nm (Xᵀ *ᵥ y) = y ⬝ᵥ (X *ᵥ (Xᵀ *ᵥ y)) := by
        rw [← sq, nm_sq, mulVec_transpose, dotProduct_mulVec]
    _ ≤ nm y * nm (X *ᵥ (Xᵀ *ᵥ y)) := (le_abs_self _).trans (dot_le _ _)
    _ ≤ nm y * (L * √n * nm (Xᵀ *ᵥ y)) := mul_le_mul_of_nonneg_left (h1 _) (nm_nonneg y)
    _ = _ := by ring

lemma Big.mono {K K' : ℝ} {M : Mat n d} (h : Big K M) (hK : K ≤ K') : Big K' M :=
  ⟨fun x => (h.fwd x).trans (mul_le_mul_of_nonneg_right hK (nm_nonneg x)),
    fun y => (h.bwd y).trans (mul_le_mul_of_nonneg_right hK (nm_nonneg y))⟩

lemma big_drift {K ρ : ℝ} (hρ : ρ ≤ 1) {X X' : Mat n d} (h : Big K X) (h' : Big K X') :
    Big (drift ρ * K) (X - blur ρ X X') := by
  have e : X - blur ρ X X' = (1 - ρ) • X - √(1 - ρ ^ 2) • X' := by unfold blur; module
  have h0 : 0 ≤ 1 - ρ := by linarith
  have h1 := Real.sqrt_nonneg (1 - ρ ^ 2)
  rw [e]
  refine ⟨fun x => ?_, fun y => ?_⟩
  · rw [Matrix.sub_mulVec, smul_mulVec, smul_mulVec]
    refine (nm_sub_le _ _).trans ?_
    rw [nm_smul, nm_smul, abs_of_nonneg h0, abs_of_nonneg h1, drift]
    have h2 := mul_le_mul_of_nonneg_left (h.fwd x) h0
    have h3 := mul_le_mul_of_nonneg_left (h'.fwd x) h1
    linarith
  · rw [transpose_sub, transpose_smul, transpose_smul, Matrix.sub_mulVec, smul_mulVec, smul_mulVec]
    refine (nm_sub_le _ _).trans ?_
    rw [nm_smul, nm_smul, abs_of_nonneg h0, abs_of_nonneg h1, drift]
    have h2 := mul_le_mul_of_nonneg_left (h.bwd y) h0
    have h3 := mul_le_mul_of_nonneg_left (h'.bwd y) h1
    linarith

/-- A bound on a matrix for all frames. -/
lemma Big.mul_le {K : ℝ} (hK : 0 ≤ K) {r : ℕ} {X : Mat n d} (h : Big K X) (M : Mat d r) :
    ‖X * M‖ ≤ K * ‖M‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq, norm_sq, Finset.sum_comm, Finset.sum_comm (γ := Fin d), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := pow_le_pow_left₀ (nm_nonneg _) (h.fwd fun a => M a j) 2
  rw [mul_pow, nm_sum, nm_sum] at h1
  exact h1

lemma Big.trans_le {K : ℝ} (hK : 0 ≤ K) {r : ℕ} {X : Mat n d} (h : Big K X) (M : Mat n r) :
    ‖Xᵀ * M‖ ≤ K * ‖M‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, norm_sq, norm_sq, Finset.sum_comm, Finset.sum_comm (γ := Fin n), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h1 := pow_le_pow_left₀ (nm_nonneg _) (h.bwd fun a => M a j) 2
  rw [mul_pow, nm_sum, nm_sum] at h1
  exact h1

end norm

variable {n d : ℕ → ℕ} {u : ℝ}

theorem big_event (h : Growing n d u) (hu : 0 < u) : ∃ L > 0,
    Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ¬ Big (L * √(n k)) X}) atTop (𝓝 0) := by
  obtain ⟨L, c, η, κ, hc, hcL, hη, hκ, hev⟩ := tame_event hu
  have hL : 0 < L := hc.trans_le hcL
  refine ⟨L, hL, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (vanish_of_exp hu hκ h (B := fun n d => {X | ¬ Tame ((√n)⁻¹ • X) L c (η * n)}) hev)
    (fun _ => bot_le) fun k => measure_mono fun X hX hno => hX (big_tame hL.le (h.pos k) hno)⟩

/-- Stability in probability of maps of the data, in units of `s k`. -/
def Calm {n d p q : ℕ → ℕ} (F : ∀ k, Mat (n k) (d k) → Mat (p k) (q k)) (s : ℕ → ℝ) : Prop :=
  Steady (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) (fun k _ X => F k X) s

lemma dirac_prod {n d : ℕ} (B : Set (Unit × Mat n d)) :
    ((Measure.dirac ()).prod (gmat (Fin n) (Fin d))) B = gmat (Fin n) (Fin d) {X | ((), X) ∈ B} := by
  rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left ()).map_apply]; rfl

section through
variable {n d : ℕ → ℕ} {u : ℝ}

/-- A map which is continuous on likely events, in the data and in two stable maps, is stable. -/
theorem calm_through (h : Growing n d u) (hu : 0 < u) {p₁ q₁ p₂ q₂ p q : ℕ → ℕ} {s₁ s₂ s : ℕ → ℝ}
    {F₁ : ∀ k, Mat (n k) (d k) → Mat (p₁ k) (q₁ k)} (h1 : Calm F₁ s₁)
    {F₂ : ∀ k, Mat (n k) (d k) → Mat (p₂ k) (q₂ k)} (h2 : Calm F₂ s₂)
    {H : ∀ k, Mat (n k) (d k) → Mat (p k) (q k)} (hs : ∀ k, 0 < s k)
    (hH : ∀ ε > 0, ∃ δ > 0, ∃ G : ∀ k, Set (Mat (n k) (d k)),
      Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) (G k)ᶜ) atTop (𝓝 0) ∧
      ∀ᶠ k in atTop, ∀ X ∈ G k, ∀ X' ∈ G k, Big (δ * √(n k)) (X - X') →
        ‖F₁ k X - F₁ k X'‖ ≤ δ * s₁ k → ‖F₂ k X - F₂ k X'‖ ≤ δ * s₂ k →
          ‖H k X - H k X'‖ ≤ ε * s k) : Calm H s := by
  intro ε hε θ hθ
  obtain ⟨L, hL, hbig⟩ := big_event h hu
  obtain ⟨δ, hδ, G, hG, hev⟩ := hH (ε / 2) (by positivity)
  have hθ3 : 0 < θ / 3 := ENNReal.div_pos hθ.ne' (by norm_num)
  have hdr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), drift ρ * L < δ := by
    have h1 := drift_tendsto.mul_const L
    rw [zero_mul] at h1
    exact h1.eventually (gt_mem_nhds hδ)
  filter_upwards [h1 δ hδ _ hθ3, h2 δ hδ _ hθ3, hdr, eventually_corr] with ρ g1 g2 g3 hρ
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
  have hlim := ((hbig.add hbig).add hG).add hG
  simp only [add_zero] at hlim
  filter_upwards [g1, g2, (ENNReal.tendsto_nhds_zero.1 hlim) _ hθ3, hev] with k k1 k2 k3 k4
  set P := trial (Ω := fun _ => Unit) (fun _ => Measure.dirac ()) n d k with hP
  have m1 : MeasurePreserving (fun x : Unit × Mat (n k) (d k) × Mat (n k) (d k) => x.2) P _ :=
    measurePreserving_snd
  have m2 : MeasurePreserving (fun x : Unit × Mat (n k) (d k) × Mat (n k) (d k) => x.2.1) P _ :=
    measurePreserving_fst.comp m1
  have m3 : MeasurePreserving (fun x : Unit × Mat (n k) (d k) × Mat (n k) (d k) => x.2.2) P _ :=
    measurePreserving_snd.comp m1
  have m4 : MeasurePreserving (fun x : Unit × Mat (n k) (d k) × Mat (n k) (d k) =>
      blur ρ x.2.1 x.2.2) P _ := (blur_law hρ2).comp m1
  have key : {x | ε * s k ≤ jolt (Ω := fun _ => Unit) (fun k _ X => H k X) ρ k x} ⊆
      ({x | δ * s₁ k ≤ jolt (Ω := fun _ => Unit) (fun k _ X => F₁ k X) ρ k x} ∪
        {x | δ * s₂ k ≤ jolt (Ω := fun _ => Unit) (fun k _ X => F₂ k X) ρ k x}) ∪
      (((fun x => x.2.1) ⁻¹' {X | ¬ Big (L * √(n k)) X} ∪
        (fun x => x.2.2) ⁻¹' {X | ¬ Big (L * √(n k)) X} ∪ (fun x => x.2.1) ⁻¹' (G k)ᶜ) ∪
        (fun x => blur ρ x.2.1 x.2.2) ⁻¹' (G k)ᶜ) := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or,
      not_not, not_le] at hno hx
    obtain ⟨⟨f1, f2⟩, ⟨⟨f3, f4⟩, f5⟩, f6⟩ := hno
    have h3 := k4 _ f5 _ f6 ((big_drift hρ.2.le f3 f4).mono (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right g3.le (Real.sqrt_nonneg _))) (le_of_lt f1) (le_of_lt f2)
    have h4 : ε * s k ≤ ε / 2 * s k := hx.trans h3
    have := mul_pos hε (hs k)
    linarith
  refine (measure_mono key).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_thirds θ]
  refine add_le_add ((measure_union_le _ _).trans (add_le_add k1 k2)) (le_trans ?_ k3)
  refine (measure_union_le _ _).trans (add_le_add ?_ (preserved_le m4 _))
  refine (measure_union_le _ _).trans (add_le_add ?_ (preserved_le m2 _))
  exact (measure_union_le _ _).trans (add_le_add (preserved_le m2 _) (preserved_le m3 _))

/-- The projected rows of a stable frame are stable in mean square. -/
lemma calm_rows (hu : 0 < u) (h : Growing n d u) {r : ℕ} {Q : ∀ k, Mat (n k) (d k) → Mat (d k) r}
    (hframe : ∀ k X, Frame (Q k X)) (hQ : Calm Q fun _ => 1) :
    Calm (fun k X => X * Q k X) fun k => √(n k) :=
  rows_steady hu h (fun k _ X => hframe k X) hQ

end through

/-- Constant maps are stable. -/
lemma calm_const {n d p q : ℕ → ℕ} {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (A : ∀ k, Mat (p k) (q k)) :
    Calm (n := n) (d := d) (fun k _ => A k) s := by
  intro ε hε θ hθ
  refine Eventually.of_forall fun ρ => Eventually.of_forall fun k => ?_
  have : {x | ε * s k ≤ jolt (Ω := fun _ => Unit) (n := n) (d := d) (fun k _ _ => A k) ρ k x} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le, jolt]
    rw [sub_self, norm_zero]
    exact mul_pos hε (hs k)
  rw [this]; simp

variable {n d : ℕ → ℕ} {u : ℝ}

/-- **Plans are stable.** The algorithm of a plan, with suitable fixed seeds, is stable and its row
laws approach the target law of the plan. -/
theorem plan_calm {r m w : ℕ} (p : Plan r m w) (h : Growing n d u) (hu : 0 < u)
    (hr : ∀ k, r ≤ d k) : ∃ ω : ∀ k, Fin (n k) → unitInterval,
      (Calm (fun k X => (p.procedure (n k) (hr k)).output m (ω k) X) fun _ => 1) ∧
      ∀ ε > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k)) {X | ENNReal.ofReal ε ≤
        W2 (rowLaw (X * (p.procedure (n k) (hr k)).output m (ω k) X)) (p.law u)}) atTop (𝓝 0) := by
  obtain ⟨ω, hω1, hω2⟩ := plan_run p h hu hr
  obtain ⟨L, hL, hbig⟩ := big_event h hu
  refine ⟨ω, ?_, hω2⟩
  have h0 := calm_const (n := n) (d := d) (s := fun _ => 1) (fun _ => one_pos) fun _ => (0 : Mat 1 1)
  refine calm_through h hu h0 h0 (fun _ => one_pos) fun ε hε => ?_
  obtain ⟨δ, hδ, hfin⟩ := finish_near p (D := |u| + 1) (c := min (1 / 2) (u / 4)) hL.le
    (by positivity) hε
  refine ⟨δ, hδ, fun k => {X | Big (L * √(n k)) X ∧ Firm p (min (1 / 2) (u / 4)) (ω k) X}, ?_, ?_⟩
  · have hlim := hbig.add hω1
    rw [add_zero] at hlim
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun _ => bot_le) fun k => (measure_mono fun X hX => ?_).trans (measure_union_le _ _)
    by_contra hno
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hno
    exact hX hno
  · filter_upwards [h.eventually one_pos 0] with k hk X hX X' hX' hXX' _ _
    have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
    have h1 : √(d k : ℝ) ≤ (|u| + 1) * √(n k) := by
      have h2 := (abs_le.1 hk.2).2
      rw [Real.sqrt_div (Nat.cast_nonneg _), sub_le_iff_le_add,
        div_le_iff₀ (Real.sqrt_pos.2 hn)] at h2
      refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
      linarith [le_abs_self u]
    have h3 := hfin (n k) (d k) (h.pos k) h1 (ω k) X X' hX.1 hX'.1 hXX' hX.2 hX'.2
    rw [← p.output_eq (hr k), ← p.output_eq (hr k)] at h3
    rw [mul_one]; exact h3

/-- **Stable procedures approach every law in the region**, with a constant number of rounds, `r`
columns per request and no seed. -/
theorem products_calm {r : ℕ} (h : Growing n d u) (hu : 0 < u) (hr : ∀ k, r ≤ d k)
    {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) {ε : ℝ} (hε : 0 < ε) :
    ∃ (ν' : Measure (Fin r → ℝ)) (m : ℕ) (P : ∀ k, Procedure Unit (n k) (d k) r r),
      IsProbabilityMeasure ν' ∧ W2 ν' ν < ENNReal.ofReal ε ∧
      (Calm (fun k X => (P k).output m () X) fun _ => 1) ∧
      ∀ e > 0, Tendsto (fun k => gmat (Fin (n k)) (Fin (d k))
        {X | ENNReal.ofReal e ≤ W2 (rowLaw (X * (P k).output m () X)) ν'}) atTop (𝓝 0) := by
  obtain ⟨hνP, hν⟩ := hν
  obtain ⟨ν₁, h1, h2⟩ := hν (ENNReal.ofReal (ε / 2)) (by simpa using by positivity)
  have hP₁ := outputs_prob ν₁ h1
  obtain ⟨m, hm⟩ := outputs_rounds h1
  obtain ⟨w, p, -, ⟨q⟩, hp⟩ := plan_exists hm (show 0 < ε / 2 by positivity)
  obtain ⟨ω, h3, h4⟩ := plan_calm p h hu hr
  have e1 : ∀ k X, ((q.procedure (n k) (hr k)).fix (ω k)).output m () X =
      (p.procedure (n k) (hr k)).output m (ω k) X := by
    intro k X
    rw [← q.output_eq]
    change (q.procedure (n k) (hr k)).frame (ω k, ((q.procedure (n k) (hr k)).fix (ω k)).replies
      () X m) = _
    rw [Procedure.fix_replies]; rfl
  refine ⟨p.law u, m, fun k => (q.procedure (n k) (hr k)).fix (ω k),
    Measure.isProbabilityMeasure_map (p.measurable_row u).aemeasurable, ?_, ?_, ?_⟩
  · calc W2 (p.law u) ν ≤ W2 (p.law u) ν₁ + W2 ν₁ ν := W2_triangle _ ν₁ _
      _ < ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) := by
          rw [W2_symm ν₁ ν]
          exact ENNReal.add_lt_add_of_le_of_lt (hp.trans_lt ENNReal.ofReal_lt_top).ne hp h2
      _ = ENNReal.ofReal ε := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
  · simp_rw [e1]; exact h3
  · simp_rw [e1]; exact h4

/-- The search given by procedures without a seed. -/
def Search.ofRun {n d : ℕ → ℕ} {r : ℕ} (f : ∀ k, Mat (n k) (d k) → Mat (d k) r)
    (hf : ∀ k, Measurable (f k)) (hF : ∀ k X, Frame (f k X)) : Search n d r where
  Ω := fun _ => Unit
  μ := fun _ => Measure.dirac ()
  run := fun k _ X => f k X
  meas := fun k => (hf k).comp measurable_snd
  frame := fun k _ X => hF k X

/-- Stable procedures approach every law in the region. -/
theorem region_stable {r : ℕ} (h : Growing n d u) (hu : 0 < u) (hr : ∀ k, r ≤ d k)
    {ν : Measure (Fin r → ℝ)} (hν : ν ∈ region r u) {ε : ℝ} (hε : 0 < ε) :
    ∃ ν' : Measure (Fin r → ℝ), IsProbabilityMeasure ν' ∧ W2 ν' ν < ENNReal.ofReal ε ∧
      ∃ S : Search n d r, Stable S.μ S.run ∧ S.Approaches ν' := by
  obtain ⟨ν', m, P, h1, h2, h3, h4⟩ := products_calm h hu hr hν hε
  let S : Search n d r := Search.ofRun (fun k X => (P k).output m () X)
    (fun k => (P k).measurable_output m measurable_const measurable_id) fun k X => (P k).orth _
  refine ⟨ν', h1, h2, S, stable_of_steady S.frame h3, fun e he => (h4 e he).congr fun k => ?_⟩
  exact (dirac_prod {x | ENNReal.ofReal e ≤ W2 (rowLaw (S.rows k x)) ν'}).symm

end Band
