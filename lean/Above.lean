import Fitting
import Random
import Pursuit.TrimFrames
/-! **The unrestricted half of the main theorem**, from the pressure formula of the projection pursuit
paper. Below the threshold every frame keeps a fixed loss, and above it some frame fits every row. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- An event that holds eventually along almost every sample has probability tending to one. -/
theorem prob_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {S : ℕ → Type*} [∀ k, MeasurableSpace (S k)]
    {m : ∀ k, Measure (S k)} [∀ k, IsProbabilityMeasure (m k)] {Y : ∀ k, Ω → S k} (hY : ∀ k, AEMeasurable (Y k) μ)
    (hm : ∀ k, μ.map (Y k) = m k) (A : ∀ k, Set (S k)) (h : ∀ᵐ ω ∂μ, ∀ᶠ k in atTop, Y k ω ∈ A k) :
    Tendsto (fun k => m k (A k)) atTop (𝓝 1) := by
  let B (N : ℕ) : Set Ω := {ω | ∀ k ≥ N, Y k ω ∈ A k}
  have hB : Monotone B := fun N M hNM ω hω k hk => hω k (hNM.trans hk)
  have hU : μ (⋃ N, B N) = 1 := by
    have h0 : (⋃ N, B N) =ᵐ[μ] univ := by
      refine eventuallyEq_univ.mpr ?_
      filter_upwards [h] with ω hω
      obtain ⟨N, hN⟩ := eventually_atTop.mp hω
      exact mem_iUnion.mpr ⟨N, hN⟩
    rw [measure_congr h0, measure_univ]
  have h1 := tendsto_measure_iUnion_atTop (μ := μ) hB
  rw [hU] at h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds (fun N => ?_) fun k => prob_le_one
  show μ (B N) ≤ m N (A N)
  rw [← hm N]
  exact (measure_mono fun ω (hω : ∀ k ≥ N, Y k ω ∈ A k) => hω N le_rfl).trans (Measure.le_map_apply (hY N) (A N))

/-- Some frame fits margin `t` on every row. -/
def Fit {n d : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) : Prop :=
  ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1 ∧ ∀ i, (toLp 2 (Uᵀ *ᵥ X i) : Ev r) ∈ Δ.cone (l i) t

/-- The root mean square distance to the cones. -/
def shortfall {n d : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ) : ℝ :=
  √((n:ℝ)⁻¹ * ∑ i, Metric.infDist (toLp 2 (Uᵀ *ᵥ X i) : Ev r) (Δ.cone (l i) t) ^ 2)

theorem soft_le_loss {n d : ℕ} (t : ℝ) (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    soft Δ t l X U ≤ shortfall Δ t l X U := by
  refine Real.le_sqrt_of_sq_le ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [soft]
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  set a : Fin n → ℝ := fun i => Metric.infDist (toLp 2 (Uᵀ *ᵥ X i) : Ev r) (Δ.cone (l i) t)
  have h1 : soft Δ t l X U ≤ (n:ℝ)⁻¹ * ∑ i, a i := by
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by positivity)
    simp only [a, push_dist]; exact min_le_right _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := a)
  rw [Finset.card_univ, Fintype.card_fin] at h2
  calc soft Δ t l X U ^ 2 ≤ ((n:ℝ)⁻¹ * ∑ i, a i) ^ 2 := pow_le_pow_left₀ (soft_nonneg Δ _ _ _ _) h1 2
    _ = (n:ℝ)⁻¹ ^ 2 * (∑ i, a i) ^ 2 := mul_pow _ _ _
    _ ≤ (n:ℝ)⁻¹ ^ 2 * (n * ∑ i, a i ^ 2) := mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (n:ℝ)⁻¹ * ∑ i, a i ^ 2 := by field_simp

/-- The frames are compact. -/
theorem frames_compact (d r : ℕ) : IsCompact {U : Matrix (Fin d) (Fin r) ℝ | Uᵀ * U = 1} := by
  have hb : {U : Matrix (Fin d) (Fin r) ℝ | Uᵀ * U = 1} ⊆ Set.pi univ fun _ => Set.pi univ fun _ => Icc (-1:ℝ) 1 := by
    intro U hU i _ j _
    have h1 := congrFun (congrFun hU j) j
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have h2 : U i j * U i j ≤ 1 := by
      rw [← h1]
      exact Finset.single_le_sum (f := fun k => Uᵀ j k * U k j) (fun k _ => mul_self_nonneg (U k j)) (Finset.mem_univ i)
    exact abs_le.mp (abs_le_one_iff_mul_self_le_one.mpr h2)
  have hK : IsCompact (Set.pi univ fun _ : Fin d => Set.pi univ fun _ : Fin r => Icc (-1:ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset (X := Matrix (Fin d) (Fin r) ℝ) hK ?_ hb
  exact isClosed_eq (by fun_prop) continuous_const

theorem exists_closed {S : Type*} [TopologicalSpace S] {d r : ℕ} {C : Set (Matrix (Fin d) (Fin r) ℝ × S)} (hC : IsClosed C) :
    IsClosed {X : S | ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1 ∧ (U, X) ∈ C} := by
  have := isCompact_iff_compactSpace.mp (frames_compact d r)
  have h1 : IsClosed ((fun p : {U : Matrix (Fin d) (Fin r) ℝ | Uᵀ * U = 1} × S => ((p.1 : Matrix (Fin d) (Fin r) ℝ), p.2)) ⁻¹' C) :=
    hC.preimage ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have h2 := isClosedMap_snd_of_compactSpace _ h1
  convert h2 using 1
  ext X
  constructor
  · rintro ⟨U, hU, h⟩; exact ⟨(⟨U, hU⟩, X), h, rfl⟩
  · rintro ⟨⟨⟨U, hU⟩, Y⟩, h, rfl⟩; exact ⟨U, hU, h⟩

theorem score_cont {n d : ℕ} (i : Fin n) :
    Continuous fun p : Matrix (Fin d) (Fin r) ℝ × (Fin n → Fin d → ℝ) => (toLp 2 (p.1ᵀ *ᵥ p.2 i) : Ev r) :=
  (PiLp.continuous_toLp 2 _).comp ((continuous_fst.matrix_transpose).matrix_mulVec ((continuous_apply i).comp continuous_snd))

theorem cone_closed (l : Fin (r + 1)) (t : ℝ) : IsClosed (Δ.cone l t) := by
  have e : Δ.cone l t = ⋂ j, ⋂ (_ : j ≠ l), {y | t ≤ ⟪y, Δ.dir l j⟫} := by ext y; simp [Simplex.cone]
  rw [e]
  exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_le continuous_const (continuous_id.inner continuous_const)

/-- A property of labels and data that is closed in the data for every label array is measurable. -/
theorem labelled_meas {n : ℕ} {S : Type*} [TopologicalSpace S] [MeasurableSpace S] [OpensMeasurableSpace S] {P : (Fin n → Fin (r + 1)) → S → Prop}
    (h : ∀ l, IsClosed {X | P l X}) : MeasurableSet {p : (Fin n → Fin (r + 1)) × S | P p.1 p.2} := by
  have e : {p : (Fin n → Fin (r + 1)) × S | P p.1 p.2} = ⋃ l, {l} ×ˢ {X | P l X} := by
    ext ⟨l, X⟩; simp
  rw [e]
  exact MeasurableSet.iUnion fun l => (MeasurableSet.singleton l).prod (h l).measurableSet

/-- The event that some frame fits is measurable. -/
theorem fit_meas {n d : ℕ} (t : ℝ) : MeasurableSet {p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) | Fit Δ t p.1 p.2} := by
  refine labelled_meas fun l => ?_
  refine exists_closed (C := {p : Matrix (Fin d) (Fin r) ℝ × (Fin n → Fin d → ℝ) | ∀ i, (toLp 2 (p.1ᵀ *ᵥ p.2 i) : Ev r) ∈ Δ.cone (l i) t}) ?_
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => (cone_closed Δ (l i) t).preimage (score_cont i)

theorem loss_meas {n d : ℕ} (t ε : ℝ) : MeasurableSet {p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) |
    ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1 ∧ shortfall Δ t p.1 p.2 U ≤ ε} := by
  refine labelled_meas (S := Fin n → Fin d → ℝ) (P := fun l X => ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1 ∧ shortfall Δ t l X U ≤ ε) fun l => ?_
  refine exists_closed (C := {p : Matrix (Fin d) (Fin r) ℝ × (Fin n → Fin d → ℝ) | shortfall Δ t l p.2 p.1 ≤ ε}) (isClosed_le ?_ continuous_const)
  exact (continuous_const.mul (continuous_finsetSum _ fun i _ => ((Metric.continuous_infDist_pt _).comp (score_cont i)).pow 2)).sqrt

variable (hr : 0 < r) (W : Systems r (coin r)) {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]

/-- The joint law of independent uniform labels and a Gaussian matrix. -/
def dataLaw (r n d : ℕ) : Measure ((Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) := (Measure.pi fun _ => die r).prod (gaussMatrix n d)

instance (r n d : ℕ) : IsProbabilityMeasure (dataLaw r n d) := inferInstanceAs (IsProbabilityMeasure ((Measure.pi fun _ => die r).prod (gaussMatrix n d)))

/-- Samples of every size, with independent matrices and the labels taken from one sequence. -/
def allLaw (r : ℕ) (n d : ℕ → ℕ) : Measure (Stream r × ∀ k, Fin (n k) → Fin (d k) → ℝ) :=
  (stream r).prod (Measure.infinitePi fun k => gaussMatrix (n k) (d k))

instance (r : ℕ) (n d : ℕ → ℕ) : IsProbabilityMeasure (allLaw r n d) :=
  inferInstanceAs (IsProbabilityMeasure ((stream r).prod (Measure.infinitePi fun k => gaussMatrix (n k) (d k))))

/-- **The input from the projection pursuit paper**, its Theorem 1 for independent uniform marks at the
vertices: the normalized log integral of every bounded Lipschitz test converges almost surely to the
variational formula. `pressure_formula` in `Pressure` proves it. -/
def PressureFormula (σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)) (α : ℝ) : Prop :=
  ∀ (L B : ℝ) (H : Joint (Ev (r + 1)) r → ℝ), BL L B H → ∀ᵐ ω ∂(allLaw r n d),
    Tendsto (logZ σ H (fun k => tags (first (n k) ω.1)) fun k => ω.2 k) atTop (𝓝 (formula α (coin r) H))

theorem all_x (k : ℕ) : Measurable (fun ω : Stream r × ∀ k, Fin (n k) → Fin (d k) → ℝ => ω.2 k) := (measurable_pi_apply k).comp measurable_snd

theorem inf_x (k : ℕ) : (Measure.infinitePi fun k => gaussMatrix (n k) (d k)).map (fun x => x k) = gaussMatrix (n k) (d k) :=
  (measurePreserving_eval_infinitePi (fun k => gaussMatrix (n k) (d k)) k).map_eq

theorem all_x_law (k : ℕ) : (allLaw r n d).map (fun ω => ω.2 k) = gaussMatrix (n k) (d k) := by
  have e : (fun ω : Stream r × ∀ k, Fin (n k) → Fin (d k) → ℝ => ω.2 k) = (fun x => x k) ∘ Prod.snd := rfl
  rw [e, ← Measure.map_map (measurable_pi_apply k) measurable_snd, allLaw, Measure.map_snd_prod, measure_univ, one_smul, inf_x]

theorem all_data (k : ℕ) : (allLaw r n d).map (fun ω => (first (n k) ω.1, ω.2 k)) = dataLaw r (n k) (d k) := by
  have e : (fun ω : Stream r × ∀ k, Fin (n k) → Fin (d k) → ℝ => (first (n k) ω.1, ω.2 k)) = Prod.map (first (n k)) (fun x => x k) := rfl
  rw [e, allLaw, ← Measure.map_prod_map _ _ (first_meas _) (measurable_pi_apply k), first_law, inf_x, dataLaw]

theorem all_data_meas (k : ℕ) : Measurable (fun ω : Stream r × ∀ k, Fin (n k) → Fin (d k) → ℝ => (first (n k) ω.1, ω.2 k)) :=
  ((first_meas _).comp measurable_fst).prodMk (all_x k)

/-- Targets whose energy level does not depend on the accuracy. -/
theorem targets' {t : ℝ} {ν : ProbabilityMeasure (Joint (Ev (r + 1)) r)}
    (h2 : ∫⁻ x, edist x 0 ^ 2 ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≠ ⊤)
    (hν : ∀ᵐ x ∂(ν : Measure (Joint (Ev (r + 1)) r)), ∃ i, x.fst = tag i ∧ x.snd ∈ Δ.cone i t) {κ : ℝ} (hκ : 0 < κ) :
    ∃ η > 0, ∀ δ > 0, ∃ ε > 0, ∀ (n d : ℕ) [NeZero n] (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ),
      W2 (emp (sample (tags l) U X)) (ν : Measure (Joint (Ev (r + 1)) r)) < ENNReal.ofReal ε →
        ∑ i, ‖Δ.push t (l i) (toLp 2 (Uᵀ *ᵥ X i))‖ ^ 2 ≤ δ * n ∧
        ∀ I : Finset (Fin n), (I.card : ℝ) ≤ η * n → ∑ i ∈ I, ‖Δ.near t (l i) (toLp 2 (Uᵀ *ᵥ X i))‖ ^ 2 ≤ κ * n := by
  obtain ⟨η, hη, ε, hε, h5⟩ := targets Δ h2 hν one_pos hκ
  refine ⟨η, hη, fun δ hδ => ?_⟩
  obtain ⟨_, _, ε', hε', h6⟩ := targets Δ h2 hν hδ one_pos
  exact ⟨min ε ε', lt_min hε hε', fun n d _ l X U hW =>
    ⟨(h6 n d l X U (hW.trans_le (ENNReal.ofReal_le_ofReal (min_le_right _ _)))).1,
      (h5 n d l X U (hW.trans_le (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).2⟩⟩

theorem coin_moment : ∫⁻ y, edist y 0 ^ 2 ∂(coin r) ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  calc ∫⁻ y, edist y 0 ^ 2 ∂(coin r) ≤ ∫⁻ _, 1 ∂(coin r) := by
        refine lintegral_mono_ae (lab_ae fun i => ?_)
        rw [edist_dist, dist_zero_right, tag_norm]; simp
    _ = 1 := by simp

section Labels
variable {c α u : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
  (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hu : u ^ 2 = α⁻¹) (hu0 : 0 < u)
include hc hn

theorem size_top : Tendsto n atTop atTop :=
  tendsto_natCast_atTop_iff.mp (tendsto_atTop_mono' _ hn (tendsto_natCast_atTop_atTop.const_mul_atTop hc))

/-- For fixed typical labels, a weak approximation of a law gives a good fit in transport distance. -/
theorem near_prob {L : Stream r} (hL : ∀ a, Tendsto (fun n : ℕ => (occurs (first n L) a : ℝ) / n) atTop (𝓝 ((r:ℝ) + 1)⁻¹))
    {ν : ProbabilityMeasure (Joint (Ev (r + 1)) r)} (hν : ∫⁻ x, edist x 0 ^ 2 ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≠ ⊤)
    (h : ∀ᵐ x ∂(Measure.infinitePi fun k => gaussMatrix (n k) (d k)), ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
      Tendsto (fun k => empP (sample (tags (first (n k) L)) (U k) (x k))) atTop (𝓝 ν)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => gaussMatrix (n k) (d k) {X | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧
      W2 (emp (sample (tags (first (n k) L)) U X)) (ν : Measure (Joint (Ev (r + 1)) r)) < ENNReal.ofReal ε}) atTop (𝓝 1) := by
  have hY (k : ℕ) : AEMeasurable (fun x : ∀ k, Fin (n k) → Fin (d k) → ℝ => x k) (Measure.infinitePi fun k => gaussMatrix (n k) (d k)) :=
    (measurable_pi_apply k).aemeasurable
  have h5 := trimming_frames (r := r) (d := d) hc hn coin_moment (marks_close (size_top hc hn) hL) hν (fun N hN => by
    refine prob_of_ae hY inf_x _ ?_
    filter_upwards [h] with x ⟨U, hU, h6⟩
    filter_upwards [h6.eventually hN] with k h7
    exact ⟨U k, hU k, _, h7, rfl⟩) hY inf_x
  refine prob_of_ae hY inf_x _ ?_
  filter_upwards [h5] with x h7
  filter_upwards [h7.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr hε))] with k h8
  simp only [iInf_lt_iff] at h8
  obtain ⟨U, hU, h9⟩ := h8
  exact ⟨U, hU, h9⟩

include hα hd hu hu0

/-- The correction applies with probability tending to one. -/
theorem fit_step {L : Stream r} {ν : ProbabilityMeasure (Joint (Ev (r + 1)) r)} (hν : ∫⁻ x, edist x 0 ^ 2 ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≠ ⊤)
    {s t : ℝ} (hst : t < s) (hon : ∀ᵐ x ∂(ν : Measure (Joint (Ev (r + 1)) r)), ∃ i, x.fst = tag i ∧ x.snd ∈ Δ.cone i s)
    (h : ∀ ε > 0, Tendsto (fun k => gaussMatrix (n k) (d k) {X | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧
      W2 (emp (sample (tags (first (n k) L)) U X)) (ν : Measure (Joint (Ev (r + 1)) r)) < ENNReal.ofReal ε}) atTop (𝓝 1)) :
    Tendsto (fun k => gaussMatrix (n k) (d k) {X | Fit Δ t (first (n k) L) X}) atTop (𝓝 1) := by
  obtain ⟨c₀, C, κ, hc₀, hC, hκ, hrow⟩ := Band.row_correction hu0
  obtain ⟨η, hη, htar⟩ := targets' Δ hν hon (show 0 < c₀ ^ 2 by positivity)
  set a := (s - t) / 4 with ha
  have ha0 : 0 < a := by rw [ha]; linarith
  obtain ⟨δ, γ, K, hδ, hγ, hK, hbad⟩ := hrow a η ha0 hη
  obtain ⟨ε, hε, hgood⟩ := htar (δ ^ 2) (by positivity)
  have hexp : Tendsto (fun k => ENNReal.ofReal (2 * Real.exp (-(κ * n k)))) atTop (𝓝 0) := by
    have h7 : Tendsto (fun k => 2 * Real.exp (-(κ * n k))) atTop (𝓝 (2 * 0)) :=
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp ((tendsto_natCast_atTop_atTop.comp (size_top hc hn)).const_mul_atTop hκ)).const_mul 2
    rw [mul_zero] at h7
    simpa using ENNReal.tendsto_ofReal h7
  have h7 := ENNReal.Tendsto.sub (h ε hε) hexp (Or.inl ENNReal.one_ne_top)
  rw [tsub_zero] at h7
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h7 tendsto_const_nhds ?_ (Eventually.of_forall fun k => prob_le_one)
  have hdim : Tendsto (fun k => (d k : ℝ) / n k) atTop (𝓝 (u ^ 2)) := by
    rw [hu]; exact (hd.inv₀ hα.ne').congr fun k => inv_div _ _
  filter_upwards [hdim.eventually (lt_mem_nhds (show u ^ 2 / 2 < u ^ 2 by nlinarith [pow_pos hu0 2])),
    hdim.eventually (gt_mem_nhds (show u ^ 2 < 2 * u ^ 2 by nlinarith [pow_pos hu0 2]))] with k d1 d2
  have hnk : 0 < n k := Nat.pos_of_ne_zero (NeZero.ne _)
  have hnk' : (0:ℝ) < n k := by exact_mod_cast hnk
  have hb := hbad (n k) (d k) hnk ((lt_div_iff₀ hnk').mp d1).le ((div_lt_iff₀ hnk').mp d2).le
  refine tsub_le_iff_right.mpr ?_
  refine le_trans (measure_mono (t := {X | Fit Δ t (first (n k) L) X} ∪ {X | ¬ ∀ r, Band.Corrects X r a η c₀ δ γ C K}) ?_)
    ((measure_union_le _ _).trans (add_le_add le_rfl hb))
  rintro X ⟨U, hU, hW⟩
  by_cases hE : ∀ r, Band.Corrects X r a η c₀ δ γ C K
  · refine Or.inl ?_
    obtain ⟨g1, g2⟩ := hgood (n k) (d k) (first (n k) L) X U hW
    refine every Δ (hE r) hδ.le (s := t) (t := s) ?_ (first (n k) L) hU g1 g2
    have : √2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc √2 * (2 * a) ≤ 2 * (2 * a) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = s - t := by rw [ha]; ring
  · exact Or.inr hE
end Labels

variable {c α u : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
  (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hu : u ^ 2 = α⁻¹) (hu0 : 0 < u) (hσ : ∀ k, Projection.Rotation.Invariant (σ k))
  (formula_holds : PressureFormula (r := r) (n := n) (d := d) σ α)
include hc hn hα hd hu hσ formula_holds

/-- **Below the unrestricted threshold no frame has a small loss.** -/
theorem loss_below {t : ℝ} (h : u ^ 2 < deltaAll Δ hr W t) : ∃ ε > 0, Tendsto (fun k => dataLaw r (n k) (d k)
    {p | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ shortfall Δ t p.1 p.2 U ≤ ε}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, h1⟩ := soft_below Δ hr W hc hn hα hd hu hσ (μ := allLaw r n d) (l := fun k ω => first (n k) ω.1) (X := fun k ω => ω.2 k)
    (fun k => (all_x k).aemeasurable) all_x_law formula_holds h
  refine ⟨ε / 2, by positivity, ?_⟩
  let A (k : ℕ) : Set ((Fin (n k) → Fin (r + 1)) × (Fin (n k) → Fin (d k) → ℝ)) :=
    {p | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ shortfall Δ t p.1 p.2 U ≤ ε / 2}
  have h2 : Tendsto (fun k => dataLaw r (n k) (d k) (A k)ᶜ) atTop (𝓝 1) := by
    refine prob_of_ae (μ := allLaw r n d) (fun k => (all_data_meas k).aemeasurable) all_data (fun k => (A k)ᶜ) ?_
    filter_upwards [h1] with ω h3
    filter_upwards [h3] with k h4
    rintro ⟨U, hU, h5⟩
    have := (h4 U hU).trans ((soft_le_loss Δ t _ _ U).trans h5)
    linarith
  have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1:ℝ≥0∞))) h2 (Or.inl ENNReal.one_ne_top)
  rw [tsub_self] at h3
  refine h3.congr fun k => ?_
  have hA : MeasurableSet (A k) := loss_meas Δ t _
  rw [prob_compl_eq_one_sub hA]
  exact ENNReal.sub_sub_cancel ENNReal.one_ne_top prob_le_one

include hu0

/-- Above the threshold, for almost every sequence of labels, some frame fits every row. -/
theorem fit_labels {t : ℝ} (h : deltaAll Δ hr W t < u ^ 2) :
    ∀ᵐ L ∂(stream r), Tendsto (fun k => gaussMatrix (n k) (d k) {X | Fit Δ t (first (n k) L) X}) atTop (𝓝 1) := by
  obtain ⟨s, hs1, hs2⟩ : ∃ s, t < s ∧ deltaAll Δ hr W s ≤ u ^ 2 := by
    have h1 := ((deltaAll_curve Δ hr W).1.tendsto t).eventually (gt_mem_nhds h)
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.mp h1
    exact ⟨t + e / 2, by linarith, (h2 (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)).le⟩
  have hxm (k : ℕ) : AEMeasurable (fun ω : Stream r × ∀ k, Fin (n k) → Fin (d k) → ℝ => ω.2 k) (allLaw r n d) := (all_x k).aemeasurable
  obtain ⟨ν, hν⟩ := supported_above Δ hr W hc hn hα hd hu hσ (μ := allLaw r n d) (l := fun k ω => first (n k) ω.1) (X := fun k ω => ω.2 k)
    hxm all_x_law formula_holds hu0 hs2
  have hν2 : ∫⁻ x, edist x 0 ^ 2 ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≠ ⊤ := by
    have e : (fun x : Joint (Ev (r + 1)) r => edist x 0 ^ 2) = fun x => ENNReal.ofReal (‖x‖ ^ 2) := by
      funext x; rw [edist_dist, dist_zero_right, ENNReal.ofReal_pow (norm_nonneg _)]
    rw [e]; exact hν.moment
  have h1 : ∀ᵐ ω ∂(allLaw r n d), ∃ U : ∀ k, Matrix (Fin (d k)) (Fin r) ℝ, (∀ k, (U k)ᵀ * U k = 1) ∧
      Tendsto (fun k => empP (sample (tags (first (n k) ω.1)) (U k) (ω.2 k))) atTop (𝓝 ν) := by
    filter_upwards [possible_laws_cost hc hn hα hd hu hσ (μ := allLaw r n d) (θ := fun k ω => tags (first (n k) ω.1)) (X := fun k ω => ω.2 k)
      hxm all_x_law formula_holds W] with ω h2
    have h3 := (h2 ν).out 0 1
    exact h3.mp hν.prices
  have h2 := Measure.ae_ae_of_ae_prod h1
  filter_upwards [h2, freq_ae] with L h3 h4
  exact fit_step Δ hc hn hα hd hu hu0 hν2 hs1 (hν.on Δ) fun ε hε => near_prob hc hn h4 hν2 h3 hε

/-- **Above the unrestricted threshold some frame fits every row.** -/
theorem fit_above {t : ℝ} (h : deltaAll Δ hr W t < u ^ 2) :
    Tendsto (fun k => dataLaw r (n k) (d k) {p | Fit Δ t p.1 p.2}) atTop (𝓝 1) := by
  have h1 := fit_labels Δ hr W hc hn hα hd hu hu0 hσ formula_holds h
  have hs (k : ℕ) := fit_meas (r := r) (n := n k) (d := d k) Δ t
  have e (k : ℕ) : dataLaw r (n k) (d k) {p | Fit Δ t p.1 p.2} =
      ∫⁻ L, gaussMatrix (n k) (d k) {X | Fit Δ t (first (n k) L) X} ∂(stream r) := by
    rw [dataLaw, Measure.prod_apply (hs k), ← first_law, lintegral_map (measurable_measure_prodMk_left (hs k)) (first_meas _)]
    rfl
  simp only [e]
  have h2 := tendsto_lintegral_of_dominated_convergence (μ := stream r) (fun _ => (1:ℝ≥0∞))
    (F := fun k L => gaussMatrix (n k) (d k) {X | Fit Δ t (first (n k) L) X}) (f := fun _ => 1)
    (fun k => (measurable_measure_prodMk_left (hs k)).comp (first_meas _)) (fun k => Eventually.of_forall fun L => prob_le_one) (by simp) h1
  simpa using h2
end Multi
#print axioms Multi.loss_below
#print axioms Multi.fit_above
