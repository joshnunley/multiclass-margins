import Pursuit.Ctrl
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Kernel.Representation
import Mathlib.MeasureTheory.Constructions.UnitInterval
/-! Laws of the mark, the increments and the controls, and their realization on a system. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law
local notation "𝕌" => unitInterval

section Abstract
variable {X E C : Type*} [MeasurableSpace X] [MeasurableSpace E] [MeasurableSpace C]

/-- A uniform variable gives two independent ones. -/
theorem split_seed : ∃ s : 𝕌 → 𝕌 × 𝕌, Measurable s ∧ (volume : Measure 𝕌).map s = (volume : Measure 𝕌).prod volume :=
  Measure.exists_measurable_map_eq _

theorem kernel_law {P : Measure X} [IsProbabilityMeasure P] {κ : Kernel X E} [IsMarkovKernel κ] {h : X → 𝕌 → E}
    (hm : Measurable (Function.uncurry h)) (hh : ∀ a, (volume : Measure 𝕌).map (h a) = κ a) :
    ((volume : Measure 𝕌).prod P).map (fun p => (p.2, h p.2 p.1)) = P ⊗ₘ κ := by
  have h1 : Measurable fun p : 𝕌 × X => (p.2, h p.2 p.1) := measurable_snd.prodMk (hm.comp measurable_swap)
  ext s hs
  rw [Measure.map_apply h1 hs, Measure.prod_apply_symm (h1 hs), Measure.compProd_apply hs]
  refine lintegral_congr fun x => ?_
  have hx : Measurable (h x) := hm.comp measurable_prodMk_left
  rw [← hh x, Measure.map_apply hx (measurable_prodMk_left hs)]
  rfl

theorem assoc_law {A : Type*} [MeasurableSpace A] {P : Measure A} {Q : Measure X} {R : Measure E} [SFinite P] [SFinite Q] [SFinite R]
    {F : X × E → C} (hF : Measurable F) :
    ((P.prod Q).prod R).map (fun p => (p.1.1, F (p.1.2, p.2))) = P.prod ((Q.prod R).map F) := by
  have h1 := (measurePreserving_prodAssoc P Q R).map_eq
  have h2 := Measure.map_prod_map P (Q.prod R) measurable_id hF
  rw [Measure.map_id, ← h1, Measure.map_map (measurable_id.prodMap hF) (MeasurableEquiv.prodAssoc).measurable] at h2
  exact h2.symm

theorem pi_meas {A ι : Type*} {G : MeasurableSpace A} {g : A → ι → E} (h : ∀ i, Measurable[G] fun x => g x i) : Measurable[G] g :=
  measurable_pi_iff.mpr h
end Abstract

variable {r : ℕ} (Θ : Type*) [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Records: the mark, the increments and the controls. -/
abbrev Rec (r N : ℕ) := Θ × (Fin N → Ev r) × (Fin (N + 1) → Ev r)

variable {Θ} {N : ℕ}

/-- An increment. -/
def nz (k : ℕ) (z : Rec Θ r N) : Ev r := if h : k < N then z.2.1 ⟨k, h⟩ else 0
/-- A control. -/
def ct (k : ℕ) (z : Rec Θ r N) : Ev r := if h : k < N + 1 then z.2.2 ⟨k, h⟩ else 0
/-- The first `p` increments and the first `q` controls. -/
def cut (p q : ℕ) (z : Rec Θ r N) : Rec Θ r N :=
  (z.1, fun i => if (i:ℕ) < p then z.2.1 i else 0, fun i => if (i:ℕ) < q then z.2.2 i else 0)
/-- Write an increment. -/
def putn (k : ℕ) (p : Rec Θ r N × Ev r) : Rec Θ r N := (p.1.1, fun i => if (i:ℕ) = k then p.2 else p.1.2.1 i, p.1.2.2)
/-- Write a control. -/
def putc (k : ℕ) (p : Rec Θ r N × Ev r) : Rec Θ r N := (p.1.1, p.1.2.1, fun i => if (i:ℕ) = k then p.2 else p.1.2.2 i)

theorem nz_cont (k : ℕ) : Continuous (nz k : Rec Θ r N → Ev r) := by
  unfold nz; split_ifs <;> fun_prop
theorem ct_cont (k : ℕ) : Continuous (ct k : Rec Θ r N → Ev r) := by
  unfold ct; split_ifs <;> fun_prop
theorem cut_cont (p q : ℕ) : Continuous (cut p q : Rec Θ r N → Rec Θ r N) := by
  unfold cut
  refine continuous_fst.prodMk (Continuous.prodMk (continuous_pi fun i => ?_) (continuous_pi fun i => ?_)) <;> split_ifs <;> fun_prop
theorem putn_cont (k : ℕ) : Continuous (putn k : Rec Θ r N × Ev r → Rec Θ r N) := by
  unfold putn
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (continuous_pi fun i => ?_) (by fun_prop)); split_ifs <;> fun_prop
theorem putc_cont (k : ℕ) : Continuous (putc k : Rec Θ r N × Ev r → Rec Θ r N) := by
  unfold putc
  refine Continuous.prodMk (by fun_prop) (Continuous.prodMk (by fun_prop) (continuous_pi fun i => ?_)); split_ifs <;> fun_prop

theorem putc_cut {k : ℕ} (hk : k < N + 1) (z : Rec Θ r N) : putc k (cut k k z, ct k z) = cut k (k + 1) z := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  show (if (i:ℕ) = k then ct k z else if (i:ℕ) < k then z.2.2 i else 0) = if (i:ℕ) < k + 1 then z.2.2 i else 0
  rcases lt_trichotomy (i:ℕ) k with h | h | h
  · rw [if_neg h.ne, if_pos h, if_pos (by omega)]
  · rw [if_pos h, if_pos (by omega), ct, dif_pos hk]; exact congrArg z.2.2 (Fin.ext h.symm)
  · rw [if_neg h.ne', if_neg (by omega), if_neg (by omega)]

theorem putn_cut {k : ℕ} (hk : k < N) (z : Rec Θ r N) : putn k (cut k (k + 1) z, nz k z) = cut (k + 1) (k + 1) z := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  show (if (i:ℕ) = k then nz k z else if (i:ℕ) < k then z.2.1 i else 0) = if (i:ℕ) < k + 1 then z.2.1 i else 0
  rcases lt_trichotomy (i:ℕ) k with h | h | h
  · rw [if_neg h.ne, if_pos h, if_pos (by omega)]
  · rw [if_pos h, if_pos (by omega), nz, dif_pos hk]; exact congrArg z.2.1 (Fin.ext h.symm)
  · rw [if_neg h.ne', if_neg (by omega), if_neg (by omega)]

theorem cut_last (z : Rec Θ r N) : cut N (N + 1) z = z := by
  refine Prod.ext rfl (Prod.ext (funext fun i => if_pos i.2) (funext fun i => if_pos i.2))

/-- Laws of records in which every increment is fresh. -/
structure Plan (b : ℕ → Mt r) (ρ : Measure Θ) (π : Measure (Rec Θ r N)) : Prop where
  prob : IsProbabilityMeasure π
  mark : π.map Prod.fst = ρ
  fresh : ∀ k < N, π.map (fun z => (cut k (k + 1) z, nz k z)) = (π.map (cut k (k + 1))).prod (gau (b k))

section Build
variable {b : ℕ → Mt r} {ρ : Measure Θ} {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  (Y : Walk N b ρ μ)

/-- The record of a process with controls `w`, up to `p` increments and `q` controls. -/
def Walk.build (p q : ℕ) (w : ℕ → Ω → Ev r) (ω : Ω) : Rec Θ r N :=
  (Y.mark ω, fun i => if (i:ℕ) < p then Y.g i ω else 0, fun i => if (i:ℕ) < q then w i ω else 0)

theorem Walk.build_meas {k p q : ℕ} (hp : p ≤ k) (_ : k ≤ N) {w : ℕ → Ω → Ev r}
    (hw : ∀ j < q, Measurable[Y.G k] (w j)) : Measurable[Y.G k] (Y.build p q w) := by
  refine (Y.mark_meas.mono (Y.mono (Nat.zero_le k)) le_rfl).prodMk (Measurable.prodMk (pi_meas fun i => ?_) (pi_meas fun i => ?_))
  · by_cases h : (i:ℕ) < p
    · simp only [if_pos h]
      exact (Y.g_meas _ (by omega)).mono (Y.mono (by omega)) le_rfl
    · simp only [if_neg h]; exact measurable_const
  · by_cases h : (i:ℕ) < q
    · simp only [if_pos h]; exact hw i h
    · simp only [if_neg h]; exact measurable_const

theorem Walk.build_congr {p q : ℕ} {w w' : ℕ → Ω → Ev r} (h : ∀ j < q, w j = w' j) : Y.build p q w = Y.build p q w' := by
  funext ω
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  show (if (i:ℕ) < q then w i ω else 0) = if (i:ℕ) < q then w' i ω else 0
  split_ifs with hi
  · rw [h i hi]
  · rfl

theorem Walk.build_putn {k q : ℕ} (w : ℕ → Ω → Ev r) (ω : Ω) :
    putn k (Y.build k q w ω, Y.g k ω) = Y.build (k + 1) q w ω := by
  refine Prod.ext rfl (Prod.ext (funext fun i => ?_) rfl)
  show (if (i:ℕ) = k then Y.g k ω else if (i:ℕ) < k then Y.g i ω else 0) = if (i:ℕ) < k + 1 then Y.g i ω else 0
  rcases lt_trichotomy (i:ℕ) k with h | h | h
  · rw [if_neg h.ne, if_pos h, if_pos (by omega)]
  · rw [if_pos h, if_pos (by omega), h]
  · rw [if_neg h.ne', if_neg (by omega), if_neg (by omega)]

theorem Walk.build_putc {k p : ℕ} (w : ℕ → Ω → Ev r) (ω : Ω) :
    putc k (Y.build p k w ω, w k ω) = Y.build p (k + 1) w ω := by
  refine Prod.ext rfl (Prod.ext rfl (funext fun i => ?_))
  show (if (i:ℕ) = k then w k ω else if (i:ℕ) < k then w i ω else 0) = if (i:ℕ) < k + 1 then w i ω else 0
  rcases lt_trichotomy (i:ℕ) k with h | h | h
  · rw [if_neg h.ne, if_pos h, if_pos (by omega)]
  · rw [if_pos h, if_pos (by omega), h]
  · rw [if_neg h.ne', if_neg (by omega), if_neg (by omega)]

/-- **Every plan is realized on a process.** -/
theorem Walk.simulate {π : Measure (Rec Θ r N)} (hπ : Plan b ρ π) :
    ∃ w : ℕ → Ω → Ev r, (∀ k ≤ N, Measurable[Y.G k] (w k)) ∧
      μ.map (Y.build N (N + 1) w) = π := by
  have := hπ.prob
  obtain ⟨s, hs, hsl⟩ := split_seed
  -- a control from the seed
  have control (k : ℕ) (hk : k ≤ N) (h : ∃ (w : ℕ → Ω → Ev r) (σ : Ω → 𝕌), (∀ j < k, Measurable[Y.G j] (w j)) ∧
      Measurable[Y.G 0] σ ∧ μ.map (fun ω => (σ ω, Y.build k k w ω)) = (volume : Measure 𝕌).prod (π.map (cut k k))) :
      ∃ (w : ℕ → Ω → Ev r) (σ : Ω → 𝕌), (∀ j < k + 1, Measurable[Y.G j] (w j)) ∧ Measurable[Y.G 0] σ ∧
        μ.map (fun ω => (σ ω, Y.build k (k + 1) w ω)) = (volume : Measure 𝕌).prod (π.map (cut k (k + 1))) := by
    obtain ⟨w, σ, hw, hσ, hl⟩ := h
    have hcm := (cut_cont (Θ := Θ) (r := r) (N := N) k k).measurable
    have hct := (ct_cont (Θ := Θ) (r := r) (N := N) k).measurable
    have : IsProbabilityMeasure (π.map (cut k k)) := Measure.isProbabilityMeasure_map hcm.aemeasurable
    obtain ⟨h, hh, hhl⟩ := Kernel.exists_measurable_map_eq_unitInterval (condDistrib (ct k) (cut k k) π)
    have hbm : Measurable[Y.G k] (Y.build k k w) :=
      Y.build_meas le_rfl hk fun j hj => (hw j hj).mono (Y.mono hj.le) le_rfl
    have hσk : Measurable[Y.G k] σ := hσ.mono (Y.mono (Nat.zero_le k)) le_rfl
    let wk (ω : Ω) : Ev r := h (Y.build k k w ω) (s (σ ω)).2
    have hwk : Measurable[Y.G k] wk := hh.comp (hbm.prodMk ((measurable_snd.comp hs).comp hσk))
    let w' : ℕ → Ω → Ev r := fun j => if j = k then wk else w j
    have e1 : w' k = wk := if_pos rfl
    have e2 (j : ℕ) (hj : j < k) : w' j = w j := if_neg hj.ne
    refine ⟨w', fun ω => (s (σ ω)).1, fun j hj => ?_, (measurable_fst.comp hs).comp hσ, ?_⟩
    · rcases (Nat.lt_succ_iff.mp hj).lt_or_eq with h1 | rfl
      · rw [e2 j h1]; exact hw j h1
      · rw [e1]; exact hwk
    · have hF : Measurable fun p : 𝕌 × Rec Θ r N => putc k (p.2, h p.2 p.1) :=
        (putc_cont k).measurable.comp (measurable_snd.prodMk (hh.comp measurable_swap))
      have hσm : Measurable σ := hσ.mono (Y.le 0) le_rfl
      have hbm' : Measurable (Y.build k k w) := hbm.mono (Y.le k) le_rfl
      have e3 : (fun ω => ((s (σ ω)).1, Y.build k (k + 1) w' ω)) =
          (fun p : (𝕌 × 𝕌) × Rec Θ r N => (p.1.1, putc k (p.2, h p.2 p.1.2))) ∘ (Prod.map s id) ∘
            fun ω => (σ ω, Y.build k k w ω) := by
        funext ω
        refine Prod.ext rfl ?_
        show Y.build k (k + 1) w' ω = putc k (Y.build k k w ω, wk ω)
        rw [← Y.build_putc w' ω, e1, Y.build_congr e2]
      have hG : Measurable fun p : (𝕌 × 𝕌) × Rec Θ r N => (p.1.1, putc k (p.2, h p.2 p.1.2)) :=
        (measurable_fst.comp measurable_fst).prodMk (hF.comp (f := fun p : (𝕌 × 𝕌) × Rec Θ r N => (p.1.2, p.2)) (by fun_prop))
      rw [e3, ← Measure.map_map hG ((hs.prodMap measurable_id).comp (hσm.prodMk hbm')),
        ← Measure.map_map (hs.prodMap measurable_id) (hσm.prodMk hbm'), hl, ← Measure.map_prod_map _ _ hs measurable_id, hsl, Measure.map_id,
        assoc_law (F := fun p : 𝕌 × Rec Θ r N => putc k (p.2, h p.2 p.1)) hF]
      congr 1
      have e4 : (fun p : 𝕌 × Rec Θ r N => putc k (p.2, h p.2 p.1)) = putc k ∘ fun p => (p.2, h p.2 p.1) := rfl
      have hp2 : Measurable fun p : 𝕌 × Rec Θ r N => (p.2, h p.2 p.1) := measurable_snd.prodMk (hh.comp measurable_swap)
      rw [e4, ← Measure.map_map (putc_cont k).measurable hp2, kernel_law hh hhl,
        compProd_map_condDistrib hct.aemeasurable, Measure.map_map (putc_cont k).measurable (hcm.prodMk hct)]
      congr 1
      funext z
      exact putc_cut (by omega) z
  -- a fresh increment
  have noise (k : ℕ) (hk : k < N) (h : ∃ (w : ℕ → Ω → Ev r) (σ : Ω → 𝕌), (∀ j < k + 1, Measurable[Y.G j] (w j)) ∧
      Measurable[Y.G 0] σ ∧ μ.map (fun ω => (σ ω, Y.build k (k + 1) w ω)) = (volume : Measure 𝕌).prod (π.map (cut k (k + 1)))) :
      ∃ (w : ℕ → Ω → Ev r) (σ : Ω → 𝕌), (∀ j < k + 1, Measurable[Y.G j] (w j)) ∧ Measurable[Y.G 0] σ ∧
        μ.map (fun ω => (σ ω, Y.build (k + 1) (k + 1) w ω)) = (volume : Measure 𝕌).prod (π.map (cut (k + 1) (k + 1))) := by
    obtain ⟨w, σ, hw, hσ, hl⟩ := h
    have hcm := (cut_cont (Θ := Θ) (r := r) (N := N) k (k + 1)).measurable
    have hnz := (nz_cont (Θ := Θ) (r := r) (N := N) k).measurable
    have : IsProbabilityMeasure (π.map (cut k (k + 1))) := Measure.isProbabilityMeasure_map hcm.aemeasurable
    have hbm : Measurable[Y.G k] (Y.build k (k + 1) w) :=
      Y.build_meas le_rfl hk.le fun j hj => (hw j hj).mono (Y.mono (Nat.lt_succ_iff.mp hj)) le_rfl
    have hσk : Measurable[Y.G k] σ := hσ.mono (Y.mono (Nat.zero_le k)) le_rfl
    have hdm : Measurable (Y.g k) := (Y.g_meas _ hk).mono (Y.le _) le_rfl
    refine ⟨w, σ, hw, hσ, ?_⟩
    have h1 := law_prod (μ := μ) (Y.le k) (Z := fun ω => (σ ω, Y.build k (k + 1) w ω)) (hσk.prodMk hbm) hdm (Y.g_indep _ hk)
    rw [hl, Y.g_law _ hk] at h1
    have hG : Measurable fun p : (𝕌 × Rec Θ r N) × Ev r => (p.1.1, putn k (p.1.2, p.2)) :=
      (measurable_fst.comp measurable_fst).prodMk ((putn_cont k).measurable.comp (f := fun p : (𝕌 × Rec Θ r N) × Ev r => (p.1.2, p.2)) (by fun_prop))
    have e3 : (fun ω => (σ ω, Y.build (k + 1) (k + 1) w ω)) =
        (fun p : (𝕌 × Rec Θ r N) × Ev r => (p.1.1, putn k (p.1.2, p.2))) ∘
          fun ω => ((σ ω, Y.build k (k + 1) w ω), Y.g k ω) := by
      funext ω
      refine Prod.ext rfl ?_
      exact (Y.build_putn w ω).symm
    have hZ : Measurable fun ω => (σ ω, Y.build k (k + 1) w ω) := (hσk.prodMk hbm).mono (Y.le k) le_rfl
    rw [e3, ← Measure.map_map hG (hZ.prodMk hdm), h1, assoc_law (F := putn k) (putn_cont k).measurable, ← hπ.fresh k hk,
      Measure.map_map (putn_cont k).measurable (hcm.prodMk hnz)]
    congr 2
    funext z
    exact putn_cut hk z
  have all (k : ℕ) (hk : k ≤ N) : ∃ (w : ℕ → Ω → Ev r) (σ : Ω → 𝕌), (∀ j < k + 1, Measurable[Y.G j] (w j)) ∧
      Measurable[Y.G 0] σ ∧ μ.map (fun ω => (σ ω, Y.build k (k + 1) w ω)) = (volume : Measure 𝕌).prod (π.map (cut k (k + 1))) := by
    induction k with
    | zero =>
      refine control 0 hk ⟨fun _ => 0, Y.seed, fun j hj => absurd hj (Nat.not_lt_zero _), ?_, ?_⟩
      · exact Y.seed_meas
      · let ι (θ : Θ) : Rec Θ r N := (θ, fun _ => 0, fun _ => 0)
        have hι : Measurable ι := measurable_id.prodMk measurable_const
        have hmark : Measurable Y.mark := Y.mark_meas.mono (Y.le 0) le_rfl
        have hseed : Measurable Y.seed := Y.seed_meas.mono (Y.le 0) le_rfl
        have h1 := (indepFun_iff_map_prod_eq_prod_map_map hseed.aemeasurable hmark.aemeasurable).mp Y.seed_indep.symm
        rw [Y.seed_law, Y.mark_law] at h1
        have e1 : (fun ω => (Y.seed ω, Y.build 0 0 (fun _ => 0) ω)) = Prod.map id ι ∘ fun ω => (Y.seed ω, Y.mark ω) := by
          funext ω
          refine Prod.ext rfl (Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_)))
          · show (if (i:ℕ) < 0 then Y.g i ω else 0) = 0
            simp
          · show (if (i:ℕ) < 0 then (0 : Ev r) else 0) = 0
            simp
        have e2 : (cut 0 0 : Rec Θ r N → Rec Θ r N) = ι ∘ Prod.fst := by
          funext z
          refine Prod.ext rfl (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
          · show (if (i:ℕ) < 0 then z.2.1 i else 0) = 0
            simp
          · show (if (i:ℕ) < 0 then z.2.2 i else 0) = 0
            simp
        have : IsProbabilityMeasure ρ := by rw [← hπ.mark]; exact Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
        have e5 : π.map (cut 0 0) = ρ.map ι := by rw [e2, ← Measure.map_map hι measurable_fst, hπ.mark]
        rw [e5, e1, ← Measure.map_map (measurable_id.prodMap hι) (hseed.prodMk hmark), h1, ← Measure.map_prod_map _ _ measurable_id hι, Measure.map_id]
    | succ k ih => exact control (k + 1) hk (noise k (by omega) (ih (by omega)))
  obtain ⟨w, σ, hw, hσ, hl⟩ := all (N) le_rfl
  refine ⟨w, fun k hk => hw k (Nat.lt_succ_iff.mpr hk), ?_⟩
  have hbm : Measurable (Y.build N (N + 1) w) :=
    (Y.build_meas le_rfl le_rfl fun j hj => (hw j hj).mono (Y.mono (Nat.lt_succ_iff.mp hj)) le_rfl).mono (Y.le _) le_rfl
  have hσm : Measurable σ := hσ.mono (Y.le 0) le_rfl
  have h1 := congrArg (Measure.map Prod.snd) hl
  have h2 : (cut (N) (N + 1) : Rec Θ r N → Rec Θ r N) = id := funext cut_last
  rw [Measure.map_map measurable_snd (hσm.prodMk hbm), h2, Measure.map_id] at h1
  refine h1.trans ?_
  have := Measure.map_snd_prod (μ := (volume : Measure 𝕌)) (ν := π)
  rw [this]; simp
end Build
end Projection.Law
#print axioms Projection.Law.Walk.simulate
