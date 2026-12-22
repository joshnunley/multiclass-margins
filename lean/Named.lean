import Succeed
import Choose
/-! The restricted half above the critical size, for given labels: one deterministic procedure for
each size, which reads the labels and is stable to noise. -/
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal ProbabilityTheory
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Procedure Growing seeds)
open Access.Exposure (gmat)
open WithLp
variable {r : ℕ} (Δ : Simplex r)
local notation "𝕌" => unitInterval

theorem coin_lab : (coin r).map lab = die r := by
  have hs (l : Fin (r + 1)) (i : Fin (r + 1)) : Measure.dirac (tag i) (lab ⁻¹' {l}) = if i = l then 1 else 0 := by
    rw [Measure.dirac_apply' _ (lab_meas (measurableSet_singleton l))]
    by_cases h : i = l
    · rw [if_pos h, Set.indicator_of_mem (by simp [lab_tag, h])]; rfl
    · rw [if_neg h, Set.indicator_of_notMem (by simp [lab_tag, h])]
  refine Measure.ext_of_singleton fun l => ?_
  rw [Measure.map_apply lab_meas (measurableSet_singleton l), die_single, coin, Measure.smul_apply, Measure.finsetSum_apply]
  simp_rw [hs]
  simp

theorem tint_law : (volume : Measure 𝕌).map (tint (r := r)) = die r := by
  have e : (tint (r := r)) = lab ∘ Prod.fst ∘ both r := rfl
  rw [e, ← Measure.map_map lab_meas (measurable_fst.comp both_meas), ← Measure.map_map measurable_fst both_meas, both_law, Measure.map_fst_prod, measure_univ,
    one_smul, coin_lab]

theorem tint_pos (l : Fin (r + 1)) : (volume : Measure 𝕌) (tint ⁻¹' {l}) = ((r:ℝ≥0∞) + 1)⁻¹ := by
  rw [← die_single l, ← tint_law, Measure.map_apply tint_meas (measurableSet_singleton l)]

/-- A row seed can be made from a label and an independent uniform variable. -/
theorem seed_exists (r : ℕ) : ∃ f : Fin (r + 1) × 𝕌 → 𝕌, Measurable f ∧ ((die r).prod volume).map f = (volume : Measure 𝕌) ∧
    ∀ l, ∀ᵐ x : 𝕌, tint (f (l, x)) = l := by
  have hne (l : Fin (r + 1)) : (volume : Measure 𝕌) (tint ⁻¹' {l}) ≠ 0 := by
    rw [tint_pos]; exact ENNReal.inv_ne_zero.2 (by finiteness)
  have hP (l : Fin (r + 1)) : IsProbabilityMeasure (volume[|tint (r := r) ⁻¹' {l}] : Measure 𝕌) := cond_isProbabilityMeasure (hne l)
  choose f hf hfl using fun l : Fin (r + 1) => (volume[|tint (r := r) ⁻¹' {l}] : Measure 𝕌).exists_measurable_map_eq
  have hm : Measurable fun p : Fin (r + 1) × 𝕌 => f p.1 p.2 := measurable_from_prod_countable_right (f := fun p : Fin (r + 1) × 𝕌 => f p.1 p.2) hf
  have ht (l : Fin (r + 1)) : MeasurableSet (tint (r := r) ⁻¹' {l}) := tint_meas (measurableSet_singleton l)
  refine ⟨_, hm, ?_, fun l => ?_⟩
  · ext A hA
    rw [Measure.map_apply hm hA, Measure.prod_apply (hm hA), lintegral_fintype]
    have h1 (l : Fin (r + 1)) : volume (Prod.mk l ⁻¹' ((fun p : Fin (r + 1) × 𝕌 => f p.1 p.2) ⁻¹' A)) * die r {l} = volume (tint (r := r) ⁻¹' {l} ∩ A) := by
      have h2 : volume (f l ⁻¹' A) = (volume[|tint (r := r) ⁻¹' {l}] : Measure 𝕌) A := by rw [← hfl l, Measure.map_apply (hf l) hA]
      change volume (f l ⁻¹' A) * _ = _
      rw [h2, die_single, ← tint_pos l, mul_comm, ← cond_mul_eq_inter (ht l) A, mul_comm]
    simp_rw [h1]
    rw [← measure_biUnion_finset (fun i _ j _ hij => ?_) fun l _ => (ht l).inter hA]
    · congr 1; ext x; simp
    · exact Set.disjoint_left.2 fun x hx hy => hij (hx.1.symm.trans hy.1)
  · have h1 : ∀ᵐ y ∂((volume : Measure 𝕌).map (f l)), y ∈ tint (r := r) ⁻¹' {l} := by
      rw [hfl l]; exact ae_cond_mem (ht l)
    exact (ae_map_iff (hf l).aemeasurable (ht l)).1 h1

section pull
variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {n d w : ℕ}

/-- Read the seed of a procedure through a map. -/
def pull (P : Procedure Ω n d w r) {g : Ω' → Ω} (hg : Measurable g) : Procedure Ω' n d w r where
  forward j x := P.forward j (g x.1, x.2)
  backward j x := P.backward j (g x.1, x.2)
  frame x := P.frame (g x.1, x.2)
  forward_meas j := (P.forward_meas j).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  backward_meas j := (P.backward_meas j).comp ((hg.comp measurable_fst).prodMk measurable_snd)
  frame_meas := P.frame_meas.comp ((hg.comp measurable_fst).prodMk measurable_snd)
  orth _ := P.orth _

theorem pull_output (P : Procedure Ω n d w r) {g : Ω' → Ω} (hg : Measurable g) (m : ℕ) (ω : Ω') (X : Matrix (Fin n) (Fin d) ℝ) :
    (pull P hg).output m ω X = P.output m (g ω) X := by
  have h (j : ℕ) : (pull P hg).replies ω X j = P.replies (g ω) X j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change (pull P hg).behind j ω X ((pull P hg).ahead j ω X ((pull P hg).replies ω X j)) = _
      rw [ih]; rfl
  change P.frame (g ω, (pull P hg).replies ω X m) = _
  rw [h]; rfl
end pull

/-- The rows of a matrix meet the margin. -/
def meetsAll (t : ℝ) {n : ℕ} (l : Fin n → Fin (r + 1)) (Y : Matrix (Fin n) (Fin r) ℝ) : Prop := ∀ a, (toLp 2 (Y a) : Ev r) ∈ Δ.cone (l a) t

theorem meetsAll_meas (t : ℝ) (n : ℕ) : MeasurableSet {x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ | meetsAll Δ t x.1 x.2} := by
  have h1 : MeasurableSet {p : Fin (r + 1) × (Fin r → ℝ) | (toLp 2 p.2 : Ev r) ∈ Δ.cone p.1 t} := by
    have e : {p : Fin (r + 1) × (Fin r → ℝ) | (toLp 2 p.2 : Ev r) ∈ Δ.cone p.1 t} = ⋃ l, (Prod.fst ⁻¹' {l} ∩ Prod.snd ⁻¹' ((toLp 2 : (Fin r → ℝ) → Ev r) ⁻¹' Δ.cone l t)) := by
      ext p; simp
    rw [e]
    exact MeasurableSet.iUnion fun l => (measurable_fst (measurableSet_singleton l)).inter (measurable_snd (toLp_meas (Δ.cone_closed l t).measurableSet))
  have e : {x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ | meetsAll Δ t x.1 x.2} =
      ⋂ a, (fun x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ => (x.1 a, x.2 a)) ⁻¹' {p | (toLp 2 p.2 : Ev r) ∈ Δ.cone p.1 t} := by
    ext x; simp [meetsAll]
  rw [e]
  refine MeasurableSet.iInter fun a => ?_
  have h2 : Measurable fun x : (Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin r) ℝ => (x.1 a, x.2 a) :=
    ((measurable_pi_apply a).comp measurable_fst).prodMk ((measurable_pi_apply a).comp measurable_snd)
  exact h2 h1

/-- **Labels as data.** Seeds can be read from the labels so that an unlikely event of the seeds and the data stays unlikely. -/
theorem read_labels (r n d : ℕ) (E : Set ((Fin n → 𝕌) × Matrix (Fin n) (Fin d) ℝ)) : ∃ g : (Fin n → Fin (r + 1)) → Fin n → 𝕌, Measurable g ∧
    ((Measure.pi fun _ : Fin n => die r).prod (gmat (Fin n) (Fin d))) {x | (g x.1, x.2) ∉ E ∧ ∀ a, tint (g x.1 a) = x.1 a}ᶜ ≤
      ((seeds n).prod (gmat (Fin n) (Fin d))) E := by
  obtain ⟨f, hf, hfl, hft⟩ := seed_exists r
  let ν : Measure (Fin n → Fin (r + 1)) := Measure.pi fun _ => die r
  let G := gmat (Fin n) (Fin d)
  let J (x : (Fin n → 𝕌) × (Fin n → Fin (r + 1))) : Fin n → 𝕌 := fun a => f (x.2 a, x.1 a)
  have hJ : Measurable J := measurable_pi_iff.2 fun a => hf.comp (((measurable_pi_apply a).comp measurable_snd).prodMk ((measurable_pi_apply a).comp measurable_fst))
  have hJl : ((seeds n).prod ν).map J = seeds n := by
    have h1 := (measurePreserving_arrowProdEquivProdArrow 𝕌 (Fin (r + 1)) (Fin n) (fun _ => volume) (fun _ => die r)).map_eq
    have h2 : J ∘ (MeasurableEquiv.arrowProdEquivProdArrow 𝕌 (Fin (r + 1)) (Fin n)) = fun x a => (f ∘ Prod.swap) (x a) := rfl
    have h3 : Measurable fun x : 𝕌 × Fin (r + 1) => (f ∘ Prod.swap) x := hf.comp measurable_swap
    change (((Measure.pi fun _ : Fin n => (volume : Measure 𝕌)).prod (Measure.pi fun _ : Fin n => die r))).map J = _
    rw [← h1, Measure.map_map hJ (MeasurableEquiv.measurable _), h2]
    have h4 := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure 𝕌).prod (die r)) (f := fun _ => f ∘ Prod.swap) fun _ => h3.aemeasurable
    rw [h4]
    have h5 : ((volume : Measure 𝕌).prod (die r)).map (f ∘ Prod.swap) = volume := by
      rw [← Measure.map_map hf measurable_swap, Measure.prod_swap, hfl]
    simp_rw [h5]; rfl
  let E' := toMeasurable ((seeds n).prod G) E
  have hE : MeasurableSet E' := measurableSet_toMeasurable _ _
  let A : Set ((Fin n → 𝕌) × ((Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin d) ℝ)) := {x | (J (x.1, x.2.1), x.2.2) ∉ E' ∧ ∀ a, tint (J (x.1, x.2.1) a) = x.2.1 a}ᶜ
  have h0 : Measurable fun x : (Fin n → 𝕌) × ((Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin d) ℝ) => J (x.1, x.2.1) :=
    hJ.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hA : MeasurableSet A := by
    refine (MeasurableSet.inter ((h0.prodMk (measurable_snd.comp measurable_snd)) hE.compl) ?_).compl
    have e : {x : (Fin n → 𝕌) × ((Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin d) ℝ) | ∀ a, tint (J (x.1, x.2.1) a) = x.2.1 a} =
        ⋂ a, {x | tint (J (x.1, x.2.1) a) = x.2.1 a} := by ext x; simp
    change MeasurableSet {x : (Fin n → 𝕌) × ((Fin n → Fin (r + 1)) × Matrix (Fin n) (Fin d) ℝ) | ∀ a, tint (J (x.1, x.2.1) a) = x.2.1 a}
    rw [e]
    exact MeasurableSet.iInter fun a => measurableSet_eq_fun (tint_meas.comp ((measurable_pi_apply a).comp h0))
      ((measurable_pi_apply a).comp (measurable_fst.comp measurable_snd))
  have hAE : ((seeds n).prod (ν.prod G)) A ≤ ((seeds n).prod G) E := by
    have h1 := (measurePreserving_prodAssoc (seeds n) ν G).measure_preimage hA.nullMeasurableSet
    rw [← h1]
    have h2 : ((seeds n).prod G) E' = (((seeds n).prod ν).prod G) (Prod.map J id ⁻¹' E') := by
      rw [← Measure.map_apply (hJ.prodMap measurable_id) hE, ← Measure.map_prod_map _ _ hJ measurable_id, hJl, Measure.map_id]
    rw [← measure_toMeasurable E, h2]
    have h3 : ∀ᵐ x ∂((seeds n).prod ν), ∀ a, tint (J x a) = x.2 a := by
      refine ae_all_iff.2 fun a => ?_
      have hS : MeasurableSet {x : Fin (r + 1) × 𝕌 | tint (f x) = x.1} := measurableSet_eq_fun (tint_meas.comp hf) measurable_fst
      have h6 : ∀ᵐ x ∂((die r).prod (volume : Measure 𝕌)), tint (f x) = x.1 := (Measure.ae_prod_iff_ae_ae hS).2 (Eventually.of_forall fun l => hft l)
      have h4 : ∀ᵐ x ∂((volume : Measure 𝕌).prod (die r)), tint (f (x.2, x.1)) = x.2 :=
        (Measure.measurePreserving_swap (μ := (volume : Measure 𝕌)) (ν := die r)).quasiMeasurePreserving.ae h6
      have h5 : MeasurePreserving (fun x : (Fin n → 𝕌) × (Fin n → Fin (r + 1)) => (x.1 a, x.2 a)) ((seeds n).prod ν) ((volume : Measure 𝕌).prod (die r)) :=
        (measurePreserving_eval (fun _ : Fin n => (volume : Measure 𝕌)) a).prod (measurePreserving_eval (fun _ : Fin n => die r) a)
      exact h5.quasiMeasurePreserving.ae h4
    have h4 : ∀ᵐ x ∂(((seeds n).prod ν).prod G), ∀ a, tint (J x.1 a) = x.1.2 a :=
      (Measure.quasiMeasurePreserving_fst (μ := (seeds n).prod ν) (ν := G)).ae h3
    refine measure_mono_ae ?_
    filter_upwards [h4] with x hx hxA
    by_contra hno
    exact hxA ⟨hno, hx⟩
  rw [Measure.prod_apply hA] at hAE
  obtain ⟨U, hU⟩ := exists_le_lintegral (μ := seeds n) (measurable_measure_prodMk_left (ν := ν.prod G) hA).aemeasurable
  refine ⟨fun l => J (U, l), hJ.comp measurable_prodMk_left, le_trans (measure_mono fun x hx => ?_) (hU.trans hAE)⟩
  intro hno
  exact hx ⟨fun h => hno.1 (subset_toMeasurable _ _ h), hno.2⟩

theorem fits_all {n d : ℕ} (t : ℝ) (p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) (U : Matrix (Fin d) (Fin r) ℝ) :
    fitsBy Δ t p U ↔ meetsAll Δ t p.1 (Matrix.of p.2 * U) := by
  have e (a : Fin n) : (Matrix.of p.2 * U) a = Uᵀ *ᵥ p.2 a := by
    funext j
    simp only [Matrix.mul_apply, mulVec, dotProduct, transpose_apply, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  simp only [fitsBy, meetsAll, e]

/-- **Theorem 1, restricted fitting, success.** Let `d / n → u²` with `u²` above the restricted threshold. One
deterministic procedure for each size reads the labels, makes at most `K (log n + 1)` rounds of products with `r`
columns and returns a frame that fits margin `t` on every row, with probability tending to one. The same sequence is
stable to noise. -/
theorem products_meet (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t < u ^ 2) {n d : ℕ → ℕ} (hg : Growing n d u) (hd : ∀ k, r ≤ d k) :
    ∃ (K : ℝ) (m : ℕ → ℕ) (P : ∀ k, Procedure (Fin (n k) → Fin (r + 1)) (n k) (d k) r r), 0 < K ∧ (∀ k, (m k : ℝ) ≤ K * (Real.log (n k) + 1)) ∧
      Tendsto (fun k => dataLaw r (n k) (d k) {p | fitsBy Δ t p ((P k).output (m k) p.1 p.2)}) atTop (𝓝 1) ∧
      Band.Stable (fun k => Measure.pi fun _ : Fin (n k) => die r) fun k l X => (P k).output (m k) l X := by
  obtain ⟨K, m, P, G, hK, hm, hG, hP, hS⟩ := rows_meet Δ hr Z hu h hg hd
  choose g hg1 hg2 using fun k => read_labels r (n k) (d k) (G k)ᶜ
  let F (k : ℕ) : Set ((Fin (n k) → Fin (r + 1)) × Matrix (Fin (n k)) (Fin (d k)) ℝ) := {x | (g k x.1, x.2) ∉ (G k)ᶜ ∧ ∀ a, tint (g k x.1 a) = x.1 a}
  let Q (k : ℕ) : Procedure (Fin (n k) → Fin (r + 1)) (n k) (d k) r r := pull (P k) (hg1 k)
  have hF : Tendsto (fun k => ((Measure.pi fun _ : Fin (n k) => die r).prod (gmat (Fin (n k)) (Fin (d k)))) (F k)ᶜ) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hG (fun _ => bot_le) hg2
  refine ⟨K, m, Q, hK, hm, ?_, ?_⟩
  · have h1 : Tendsto (fun k => dataLaw r (n k) (d k) {p | ¬ fitsBy Δ t p ((Q k).output (m k) p.1 p.2)}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hF (fun _ => bot_le) fun k => ?_
      refine measure_mono fun x hx hxF => hx ?_
      have h2 := hP k (g k x.1, x.2) (not_not.1 hxF.1)
      rw [fits_all]
      intro a
      have h3 := h2 a
      rw [hxF.2 a] at h3
      change (toLp 2 ((Matrix.of x.2 * (pull (P k) (hg1 k)).output (m k) x.1 (Matrix.of x.2)) a) : Ev r) ∈ Δ.cone (x.1 a) t
      rw [pull_output]; exact h3
    have h2 (k : ℕ) : dataLaw r (n k) (d k) {p | fitsBy Δ t p ((Q k).output (m k) p.1 p.2)} =
        1 - dataLaw r (n k) (d k) {p | ¬ fitsBy Δ t p ((Q k).output (m k) p.1 p.2)} := by
      have h3 : MeasurableSet {p : (Fin (n k) → Fin (r + 1)) × (Fin (n k) → Fin (d k) → ℝ) | fitsBy Δ t p ((Q k).output (m k) p.1 p.2)} := by
        simp_rw [fits_all]
        have h4 : Measurable fun x : (Fin (n k) → Fin (r + 1)) × Matrix (Fin (n k)) (Fin (d k)) ℝ => (x.1, x.2 * (Q k).output (m k) x.1 x.2) :=
          measurable_fst.prodMk (Access.Exposure.measurable_mmul measurable_snd ((Q k).measurable_output (m k) measurable_fst measurable_snd))
        exact h4 (meetsAll_meas Δ t (n k))
      have h4 := prob_compl_eq_one_sub (μ := dataLaw r (n k) (d k)) h3.compl
      rw [compl_compl] at h4
      exact h4
    simp_rw [h2]
    have h3 := ENNReal.Tendsto.sub (tendsto_const_nhds (x := (1 : ℝ≥0∞)) (f := atTop (α := ℕ))) h1 (Or.inl ENNReal.one_ne_top)
    rwa [tsub_zero] at h3
  · refine Band.stable_of_steady (fun k l X => (Q k).orth _) (Band.settled_steady hg hu hF (fun _ => one_pos) fun e he => ?_)
    obtain ⟨δ, hδ, hev⟩ := hS e he
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hev] with k hk l X X' g1 g2 g3
    have h1 := hk (g k l) X X' (not_not.1 g1.1) (not_not.1 g2.1) g3
    simp only [Q, pull_output]
    exact h1
end Multi
#print axioms Multi.products_meet
