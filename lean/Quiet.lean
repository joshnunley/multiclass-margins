import Pursue
import Bands.Sway
/-! Maps that are uniformly continuous on likely sets are stable to noise. The algorithm of a plan with random row
seeds, and the correction steps after it, have this property. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
set_option linter.unusedSectionVars false
noncomputable section
namespace Band
open Access Access.Exposure

section settled
variable {n d : ℕ → ℕ} {u : ℝ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]

/-- Uniform continuity in the data on the sets `G k`, for each value of the seed. The change of the data is measured by
its operator norm in units of `√n`, and the change of the output in units of `s k`. -/
def Settled (G : ∀ k, Set (Ω k × Mat (n k) (d k))) {p q : ℕ → ℕ} (F : ∀ k, Ω k → Mat (n k) (d k) → Mat (p k) (q k)) (s : ℕ → ℝ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ᶠ k in atTop, ∀ ω X X', (ω, X) ∈ G k → (ω, X') ∈ G k → Big (δ * √(n k)) (X - X') → ‖F k ω X - F k ω X'‖ ≤ ε * s k

/-- Maps which are settled on likely sets are stable in probability. -/
theorem settled_steady (h : Growing n d u) (hu : 0 < u) {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)] {G : ∀ k, Set (Ω k × Mat (n k) (d k))}
    (hG : Tendsto (fun k => ((μ k).prod (gmat (Fin (n k)) (Fin (d k)))) (G k)ᶜ) atTop (𝓝 0)) {p q : ℕ → ℕ} {F : ∀ k, Ω k → Mat (n k) (d k) → Mat (p k) (q k)}
    {s : ℕ → ℝ} (hs : ∀ k, 0 < s k) (hF : Settled G F s) : Steady μ F s := by
  intro ε hε θ hθ
  obtain ⟨L, hL, hbig⟩ := big_event h hu
  obtain ⟨δ, hδ, hev⟩ := hF (ε / 2) (by positivity)
  have hdr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), drift ρ * L < δ := by
    have h1 := drift_tendsto.mul_const L
    rw [zero_mul] at h1
    exact h1.eventually (gt_mem_nhds hδ)
  filter_upwards [hdr, eventually_corr] with ρ g3 hρ
  have hρ2 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ.1.le hρ.2.le
  have hlim := ((hbig.add hbig).add hG).add hG
  simp only [add_zero] at hlim
  filter_upwards [(ENNReal.tendsto_nhds_zero.1 hlim) _ hθ, hev] with k k3 k4
  set P := trial μ n d k with hP
  have m1 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2) P _ := measurePreserving_snd
  have m2 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.1) P _ := measurePreserving_fst.comp m1
  have m3 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.2) P _ := measurePreserving_snd.comp m1
  have m5 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => (x.1, x.2.1)) P _ :=
    (MeasurePreserving.id (μ k)).prod measurePreserving_fst
  have m6 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => (x.1, blur ρ x.2.1 x.2.2)) P _ :=
    (MeasurePreserving.id (μ k)).prod (blur_law hρ2)
  have key : {x | ε * s k ≤ jolt F ρ k x} ⊆
      (((fun x => x.2.1) ⁻¹' {X | ¬ Big (L * √(n k)) X} ∪ (fun x => x.2.2) ⁻¹' {X | ¬ Big (L * √(n k)) X} ∪
        (fun x => (x.1, x.2.1)) ⁻¹' (G k)ᶜ) ∪ (fun x => (x.1, blur ρ x.2.1 x.2.2)) ⁻¹' (G k)ᶜ) := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_compl_iff, not_or, not_not] at hno hx
    obtain ⟨⟨⟨f3, f4⟩, f5⟩, f6⟩ := hno
    have h3 := k4 _ _ _ f5 f6 ((big_drift hρ.2.le f3 f4).mono (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right g3.le (Real.sqrt_nonneg _)))
    have h4 : ε * s k ≤ ε / 2 * s k := hx.trans h3
    have := mul_pos hε (hs k)
    linarith
  refine (measure_mono key).trans (le_trans ?_ k3)
  refine (measure_union_le _ _).trans (add_le_add ?_ (preserved_le m6 _))
  refine (measure_union_le _ _).trans (add_le_add ?_ (preserved_le m5 _))
  exact (measure_union_le _ _).trans (add_le_add (preserved_le m2 _) (preserved_le m3 _))

/-- The projected rows of a settled frame are settled. -/
theorem rows_settled {r : ℕ} {G : ∀ k, Set (Ω k × Mat (n k) (d k))} {L : ℝ} (hL : 0 ≤ L) (hG : ∀ k, ∀ x ∈ G k, Big (L * √(n k)) x.2)
    {Q : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r} (hframe : ∀ k ω X, Frame (Q k ω X)) (hQ : Settled G Q fun _ => 1) :
    Settled G (fun k ω X => X * Q k ω X) fun k => √(n k) := by
  intro ε hε
  obtain ⟨δ, hδ, hev⟩ := hQ (ε / (2 * (L + 1))) (by positivity)
  refine ⟨min δ (ε / (2 * (√r + 1))), by positivity, ?_⟩
  filter_upwards [hev] with k hk ω X X' h1 h2 h3
  have hs := Real.sqrt_nonneg (n k : ℝ)
  have h4 := hk ω X X' h1 h2 (h3.mono (mul_le_mul_of_nonneg_right (min_le_left _ _) hs))
  have h5 := (h3.mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hs)).mul_le (by positivity) (Q k ω X)
  have h6 := (hG k _ h2).mul_le (by positivity) (Q k ω X - Q k ω X')
  rw [frame_norm (hframe k ω X)] at h5
  have e : X * Q k ω X - X' * Q k ω X' = (X - X') * Q k ω X + X' * (Q k ω X - Q k ω X') := by
    rw [Matrix.sub_mul, Matrix.mul_sub]; abel
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have h7 : ε / (2 * (√r + 1)) * √(n k) * √r ≤ ε / 2 * √(n k) := by
    have : ε / (2 * (√r + 1)) * √r ≤ ε / 2 := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.sqrt_nonneg (r : ℝ)]
    calc _ = ε / (2 * (√r + 1)) * √r * √(n k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right this hs
  have h8 : L * √(n k) * ‖Q k ω X - Q k ω X'‖ ≤ ε / 2 * √(n k) := by
    have h9 := mul_le_mul_of_nonneg_left h4 (show 0 ≤ L * √(n k) by positivity)
    have h10 : L * (ε / (2 * (L + 1))) ≤ ε / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    calc _ ≤ L * √(n k) * (ε / (2 * (L + 1)) * 1) := h9
      _ = L * (ε / (2 * (L + 1))) * √(n k) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h10 hs
  linarith

/-- The correction steps keep a frame settled, for any numbers `m k` of steps. -/
theorem correct_settled {r : ℕ} {a η δ L c γ N s : ℝ} (ha : 0 < a) (hc : 0 < c) (hcL : c ≤ L) (hγ : 0 < γ) (hγ1 : γ * (2 * L + 4 * L ^ 2) ≤ 1)
    (hs1 : s ≤ 1) (hsc : c / 4 + s ≤ c / 2) (hn : ∀ k, 0 < n k) {G : ∀ k, Set (Ω k × Mat (n k) (d k))}
    {Q : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r} {Y : ∀ k, Ω k → Mat (n k) (d k) → Mat (n k) r} (hframe : ∀ k ω X, Frame (Q k ω X))
    (hG : ∀ k, ∀ x ∈ G k, Prepares x.2 r a η δ L c N s ∧ Admits η (c / 4) δ x.2 (Y k x.1 x.2) (Q k x.1 x.2))
    (hQ : Settled G Q fun _ => 1) (hY : Settled G Y fun k => √(n k)) (m : ℕ → ℕ) :
    Settled G (fun k ω X => correct X (Y k ω X) a γ (Q k ω X) (m k)) fun _ => 1 := by
  intro ε hε
  have hL : 0 < L := hc.trans_le hcL
  obtain ⟨q, hq⟩ : ∃ q, q = 1 - γ * c ^ 2 / 8 := ⟨_, rfl⟩
  have hγc : 0 < γ * c ^ 2 := by positivity
  have hq0 : 0 ≤ q := by
    have h6 : γ * c ^ 2 ≤ γ * L ^ 2 := by gcongr
    have h7 : 0 ≤ γ * L := by positivity
    linarith
  have hq1 : q < 1 := by linarith
  obtain ⟨j, hj⟩ : ∃ j : ℕ, 32 * L / c ^ 2 * q ^ j < ε / 2 := by
    have h1 := (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (32 * L / c ^ 2)
    rw [mul_zero] at h1
    exact (h1.eventually (gt_mem_nhds (by positivity))).exists
  have hS0 := slope_nonneg (r := r) hL.le hγ.le
  obtain ⟨S, hS⟩ : ∃ S, S = (slope L γ r + 1) ^ j := ⟨_, rfl⟩
  have hSpos : 0 < S := by rw [hS]; positivity
  obtain ⟨e, he⟩ : ∃ e, e = ε / (8 * S) := ⟨_, rfl⟩
  have he0 : 0 < e := by rw [he]; positivity
  obtain ⟨δ₁, hδ₁, h1⟩ := hQ e he0
  obtain ⟨δ₂, hδ₂, h2⟩ := hY e he0
  refine ⟨min (min δ₁ δ₂) e, by positivity, ?_⟩
  filter_upwards [h1, h2] with k k1 k2 ω X X' g1 g2 hX
  have hn' : (0 : ℝ) < n k := by exact_mod_cast hn k
  have hsn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 hn'
  have f1 := k1 ω X X' g1 g2 (hX.mono (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) hsn.le))
  have f2 := k2 ω X X' g1 g2 (hX.mono (mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (min_le_right _ _)) hsn.le))
  have f3 : Big (e * √(n k)) (X - X') := hX.mono (mul_le_mul_of_nonneg_right (min_le_right _ _) hsn.le)
  have r1 := (hG k _ g1).1.2 _ _ (hframe k ω X) (hG k _ g1).2.1 (hG k _ g1).2.2
  have r2 := (hG k _ g2).1.2 _ _ (hframe k ω X') (hG k _ g2).2.1 (hG k _ g2).2.2
  have b1 (M : Mat (d k) r) : ‖((√(n k : ℝ))⁻¹ • X - (√(n k : ℝ))⁻¹ • X') * M‖ ≤ e * ‖M‖ := by
    rw [← smul_sub, Matrix.smul_mul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, inv_mul_le_iff₀ hsn]
    refine (f3.mul_le (by positivity) M).trans (le_of_eq (by ring))
  have b2 (M : Mat (n k) r) : ‖((√(n k : ℝ))⁻¹ • X - (√(n k : ℝ))⁻¹ • X')ᵀ * M‖ ≤ e * ‖M‖ := by
    rw [← smul_sub, transpose_smul, Matrix.smul_mul, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, inv_mul_le_iff₀ hsn]
    refine (f3.trans_le (by positivity) M).trans (le_of_eq (by ring))
  have h3 := runs_close r1 r2 hc hcL (by positivity) hγ hγ1 (by positivity) hs1 hsc he0.le b1 b2 j (m k)
  have h4 : ‖(√(n k : ℝ))⁻¹ • Y k ω X - (√(n k : ℝ))⁻¹ • Y k ω X'‖ ≤ e := by
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, inv_mul_le_iff₀ hsn, mul_comm]
    exact f2
  rw [mul_one] at f1
  rw [← hS, ← hq] at h3
  have h5 : S * (e + ‖Q k ω X - Q k ω X'‖ + ‖(√(n k : ℝ))⁻¹ • Y k ω X - (√(n k : ℝ))⁻¹ • Y k ω X'‖) ≤ S * (e + e + e) :=
    mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl f1) h4) hSpos.le
  have h6 : S * (e + e + e) = 3 / 8 * ε := by rw [he]; field_simp; ring
  rw [mul_one]
  refine h3.trans ?_
  linarith
end settled

section plans
variable {r m w : ℕ} (p : Plan r m w)

/-- The directions of a plan are measurable in the seeds and the matrix. -/
theorem dirs_meas {n d : ℕ} (k : ℕ) : Measurable fun x : (Fin n → unitInterval) × Mat n d => p.dirs x.1 x.2 k := by
  refine measurable_link (F := fun x : (Fin n → unitInterval) × Mat n d => p.pairStep x.1 x.2) (fun k => ?_) k
  have h1 (l : ℕ) : Measurable fun q : ((Fin n → unitInterval) × Mat n d) × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) => q.2 l :=
    (measurable_pi_apply l).comp measurable_snd
  have h0 : Measurable fun q : ((Fin n → unitInterval) × Mat n d) × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) => q.1.2 := measurable_snd.comp measurable_fst
  have h2 : Measurable fun q : ((Fin n → unitInterval) × Mat n d) × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) => fun l => q.1.2 *ᵥ (q.2 l).2 - √d • (q.2 l).1 := by
    refine measurable_pi_iff.2 fun l => ?_
    have e2 : Measurable fun q : ((Fin n → unitInterval) × Mat n d) × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) => √(d : ℝ) • (q.2 l).1 := by
      refine measurable_pi_iff.2 fun a => ?_
      simp only [Pi.smul_apply, smul_eq_mul]
      exact ((measurable_pi_apply a).comp (measurable_fst.comp (h1 l))).const_mul _
    exact (measurable_mvec h0 (measurable_snd.comp (h1 l))).sub e2
  have h3 : Measurable fun q : ((Fin n → unitInterval) × Mat n d) × (ℕ → (Fin n → ℝ) × (Fin d → ℝ)) =>
      (if k < w then (0 : Fin n → ℝ) else gs k (fun l => (q.2 l).1) (p.rows q.1.1 (fun l => q.1.2 *ᵥ (q.2 l).2 - √d • (q.2 l).1) k)) := by
    split_ifs
    · exact measurable_const
    · refine measurable_gs k (measurable_pi_iff.2 fun l => measurable_fst.comp (h1 l)) ?_
      exact (p.measurable_rows (n := n) k).comp ((measurable_fst.comp measurable_fst).prodMk h2)
  refine h3.prodMk (measurable_gs k (measurable_pi_iff.2 fun l => measurable_snd.comp (h1 l)) ?_)
  by_cases hk : k < w
  · simp only [if_pos hk]; exact measurable_const
  · simp only [if_neg hk] at h3 ⊢
    exact measurable_mvec (measurable_mtrans h0) h3

theorem firm_joint {n d : ℕ} (c : ℝ) : MeasurableSet {x : (Fin n → unitInterval) × Mat n d | Firm p c x.1 x.2} := by
  have hL (l : ℕ) : Measurable fun x : (Fin n → unitInterval) × Mat n d => (p.dirs x.1 x.2 l).1 := measurable_fst.comp (dirs_meas p l)
  have hR (l : ℕ) : Measurable fun x : (Fin n → unitInterval) × Mat n d => (p.dirs x.1 x.2 l).2 := measurable_snd.comp (dirs_meas p l)
  have r1 (k : ℕ) : Measurable fun x : (Fin n → unitInterval) × Mat n d => rawL p x.1 x.2 k := by
    have h1 : Measurable fun x : (Fin n → unitInterval) × Mat n d => fun l => x.2 *ᵥ (p.dirs x.1 x.2 l).2 - √d • (p.dirs x.1 x.2 l).1 := by
      refine measurable_pi_iff.2 fun l => ?_
      have e2 : Measurable fun x : (Fin n → unitInterval) × Mat n d => √(d : ℝ) • (p.dirs x.1 x.2 l).1 := by
        refine measurable_pi_iff.2 fun a => ?_
        simp only [Pi.smul_apply, smul_eq_mul]
        exact ((measurable_pi_apply a).comp (hL l)).const_mul _
      exact (measurable_mvec measurable_snd (hR l)).sub e2
    exact (p.measurable_rows (n := n) k).comp (measurable_fst.prodMk h1)
  have r2 (k : ℕ) : Measurable fun x : (Fin n → unitInterval) × Mat n d => rawR p x.1 x.2 k := measurable_mvec (measurable_mtrans measurable_snd) (hL k)
  have h1 (k : ℕ) : MeasurableSet {x : (Fin n → unitInterval) × Mat n d | c * √n ≤ nm (past k (fun l => (p.dirs x.1 x.2 l).1) (rawL p x.1 x.2 k))} :=
    measurableSet_le measurable_const (measurable_nm.comp (measurable_past k hL (r1 k)))
  have h2 (k : ℕ) : MeasurableSet {x : (Fin n → unitInterval) × Mat n d | c * √n ≤ nm (past k (fun l => (p.dirs x.1 x.2 l).2) (rawR p x.1 x.2 k))} :=
    measurableSet_le measurable_const (measurable_nm.comp (measurable_past k hR (r2 k)))
  have h3 := p.measurable_combine hR
  have h4 : Measurable fun x : (Fin n → unitInterval) × Mat n d => (p.combine fun k => (p.dirs x.1 x.2 k).2)ᵀ * (p.combine fun k => (p.dirs x.1 x.2 k).2) :=
    measurable_mmul (measurable_mtrans h3) h3
  have e : {x : (Fin n → unitInterval) × Mat n d | Firm p c x.1 x.2} =
      ((⋂ k, ⋂ (_ : k < (m + 1) * w), ⋂ (_ : w ≤ k), ⋂ (_ : p.φ k ≠ 0),
        {x : (Fin n → unitInterval) × Mat n d | c * √n ≤ nm (past k (fun l => (p.dirs x.1 x.2 l).1) (rawL p x.1 x.2 k))}) ∩
      ⋂ k, ⋂ (_ : k < (m + 1) * w), ⋂ (_ : w ≤ k), ⋂ (_ : p.φ k ≠ 0),
        {x : (Fin n → unitInterval) × Mat n d | c * √n ≤ nm (past k (fun l => (p.dirs x.1 x.2 l).2) (rawR p x.1 x.2 k))}) ∩
      ⋂ i, ⋂ j, {x : (Fin n → unitInterval) × Mat n d | ((p.combine fun k => (p.dirs x.1 x.2 k).2)ᵀ * (p.combine fun k => (p.dirs x.1 x.2 k).2)) i j =
        (1 : Matrix _ _ ℝ) i j} := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.left, h.right⟩, fun i j => congrFun (congrFun h.whole i) j⟩, fun h => ⟨h.1.1, h.1.2, Matrix.ext h.2⟩⟩
  rw [e]
  exact ((MeasurableSet.iInter fun k => .iInter fun _ => .iInter fun _ => .iInter fun _ => h1 k).inter
    (MeasurableSet.iInter fun k => .iInter fun _ => .iInter fun _ => .iInter fun _ => h2 k)).inter
    (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => measurableSet_eq_fun (measurable_entry h4 i j) measurable_const)

variable {n d : ℕ → ℕ} {u : ℝ}

/-- With random row seeds the algorithm of a plan is firm with probability tending to one. -/
theorem firm_prob (h : Growing n d u) (hu : 0 < u) :
    Tendsto (fun k => ((seeds (n k)).prod (gmat (Fin (n k)) (Fin (d k)))) {x | ¬ Firm p (min (1 / 2) (u / 4)) x.1 x.2}) atTop (𝓝 0) := by
  obtain ⟨δ, h0, h1, hf⟩ := firm_uniform p hu
  obtain ⟨κ, hκ, D, hD⟩ := good_event h0 h1 (le_max_left 1 ((|u| + 1) ^ 2))
  have hd : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp h.large
  have h2 : Tendsto (fun k => ENNReal.ofReal (Real.exp (-(κ * d k)))) atTop (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal (Real.tendsto_exp_neg_atTop_nhds_zero.comp (hd.const_mul_atTop hκ))
  have h3 := h2.add ((p.typical_prob u h0).comp (tendsto_natCast_atTop_iff.1 (growing_points h hu)))
  rw [add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [h.eventually h0 (max D ⌈δ⁻¹⌉₊), h.eventually one_pos D, hd.eventually_ge_atTop (((m + 1) * w : ℕ) / κ)] with k hk hk1 h4
  refine p.run_prob (firm_joint p _).compl (p.measurableSet_typical u δ (h.pos k)) (δ := δ) (fun ω => ?_) fun ω ξ X hG hT hX => ?_
  · refine hD (n k) (d k) _ hk1.1 (Access.ratio_bound (h.pos k) le_rfl hk1.2) ?_ _
    rw [div_le_iff₀ hκ] at h4
    linarith
  · exact hX (hf (n k) (d k) (h.pos k) (Nat.ceil_le.1 ((le_max_right _ _).trans hk.1)) hk.2 ω ξ hG (not_not.1 hT) _ fun i hi => fits_fill _ ξ hi X)

/-- The algorithm of a plan is settled where it is firm. -/
theorem plan_settled (h : Growing n d u) (hu : 0 < u) (hr : ∀ k, r ≤ d k) {L : ℝ} (hL : 0 ≤ L) {G : ∀ k, Set ((Fin (n k) → unitInterval) × Mat (n k) (d k))}
    (hG : ∀ k, ∀ x ∈ G k, Big (L * √(n k)) x.2 ∧ Firm p (min (1 / 2) (u / 4)) x.1 x.2) :
    Settled G (fun k ω X => (p.procedure (n k) (hr k)).output m ω X) fun _ => 1 := by
  intro ε hε
  obtain ⟨δ, hδ, hfin⟩ := finish_near p (D := |u| + 1) (c := min (1 / 2) (u / 4)) hL (by positivity) hε
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [h.eventually one_pos 0] with k hk ω X X' hX hX' hXX'
  have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  have h1 : √(d k : ℝ) ≤ (|u| + 1) * √(n k) := by
    have h2 := (abs_le.1 hk.2).2
    rw [Real.sqrt_div (Nat.cast_nonneg _), sub_le_iff_le_add, div_le_iff₀ (Real.sqrt_pos.2 hn)] at h2
    refine h2.trans (mul_le_mul_of_nonneg_right ?_ (Real.sqrt_nonneg _))
    linarith [le_abs_self u]
  have h3 := hfin (n k) (d k) (h.pos k) h1 ω X X' (hG k _ hX).1 (hG k _ hX').1 hXX' (hG k _ hX).2 (hG k _ hX').2
  rw [← p.output_eq (hr k), ← p.output_eq (hr k)] at h3
  rw [mul_one]; exact h3
end plans
end Band
#print axioms Band.correct_settled
#print axioms Band.firm_prob
#print axioms Band.plan_settled
#print axioms Band.settled_steady
