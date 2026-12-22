import Above
/-! The unrestricted half of the main theorem as a statement about procedures. A measurable procedure
takes the first frame of a fixed dense sequence that fits every row. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix TopologicalSpace
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- A frame fits margin `t` on every row. -/
def fitsBy {n d : ℕ} (t : ℝ) (p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) (U : Matrix (Fin d) (Fin r) ℝ) : Prop :=
  ∀ i, (toLp 2 (Uᵀ *ᵥ p.2 i) : Ev r) ∈ Δ.cone (p.1 i) t

theorem fitsBy_meas {n d : ℕ} (t : ℝ) (U : Matrix (Fin d) (Fin r) ℝ) :
    MeasurableSet {p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) | fitsBy Δ t p U} := by
  refine labelled_meas (S := Fin n → Fin d → ℝ) (P := fun l X => fitsBy Δ t (l, X) U) fun l => ?_
  have e : {X : Fin n → Fin d → ℝ | fitsBy Δ t (l, X) U} = ⋂ i, (fun X => (toLp 2 (Uᵀ *ᵥ X i) : Ev r)) ⁻¹' Δ.cone (l i) t := by
    ext X; simp [fitsBy]
  rw [e]
  exact isClosed_iInter fun i => (cone_closed Δ (l i) t).preimage ((score_cont i).comp (continuous_const.prodMk continuous_id))

/-- A frame that fits with room can be moved slightly. -/
theorem fits_open {n d : ℕ} {s t : ℝ} (hst : t < s) {p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)} {U : Matrix (Fin d) (Fin r) ℝ}
    (h : fitsBy Δ s p U) : ∀ᶠ V in 𝓝 U, fitsBy Δ t p V := by
  refine eventually_all.mpr fun i => ?_
  have hc : Continuous fun V : Matrix (Fin d) (Fin r) ℝ => (toLp 2 (Vᵀ *ᵥ p.2 i) : Ev r) :=
    (score_cont i).comp (continuous_id.prodMk continuous_const)
  have h1 : ∀ j, j ≠ p.1 i → ∀ᶠ V in 𝓝 U, t ≤ ⟪(toLp 2 (Vᵀ *ᵥ p.2 i) : Ev r), Δ.dir (p.1 i) j⟫ := fun j hj =>
    (((hc.inner continuous_const).tendsto U).eventually (lt_mem_nhds (hst.trans_le (h i j hj)))).mono fun V hV => le_of_lt hV
  have h2 : ∀ᶠ V in 𝓝 U, ∀ j, j ≠ p.1 i → t ≤ ⟪(toLp 2 (Vᵀ *ᵥ p.2 i) : Ev r), Δ.dir (p.1 i) j⟫ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = p.1 i
    · exact Eventually.of_forall fun V h => absurd hj h
    · exact (h1 j hj).mono fun V hV _ => hV
  exact h2

/-- **A measurable choice of the frame.** -/
theorem choice {n d : ℕ} [MeasurableSpace (Matrix (Fin d) (Fin r) ℝ)] (hne : ∃ U : Matrix (Fin d) (Fin r) ℝ, Uᵀ * U = 1) {s t : ℝ} (hst : t < s) :
    ∃ Q : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ) → Matrix (Fin d) (Fin r) ℝ, Measurable Q ∧ (∀ p, (Q p)ᵀ * Q p = 1) ∧
      ∀ p, Fit Δ s p.1 p.2 → fitsBy Δ t p (Q p) := by
  classical
  obtain ⟨U₀, hU₀⟩ := hne
  let F := {U : Matrix (Fin d) (Fin r) ℝ // Uᵀ * U = 1}
  have : SecondCountableTopology (Matrix (Fin d) (Fin r) ℝ) := inferInstanceAs (SecondCountableTopology (Fin d → Fin r → ℝ))
  have : SecondCountableTopology F := TopologicalSpace.Subtype.secondCountableTopology _
  have : SeparableSpace F := inferInstance
  have : Nonempty F := ⟨⟨U₀, hU₀⟩⟩
  let V (m : ℕ) : F := denseSeq F m
  have hex (p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) (hp : Fit Δ s p.1 p.2) : ∃ m, fitsBy Δ t p (V m).1 := by
    obtain ⟨U, hU, h⟩ := hp
    have h1 : ∀ᶠ V : F in 𝓝 (⟨U, hU⟩ : F), fitsBy Δ t p V.1 := (continuous_subtype_val.tendsto (⟨U, hU⟩ : F)).eventually (fits_open Δ hst h)
    obtain ⟨m, hm⟩ := (denseRange_denseSeq F).exists_mem_open isOpen_interior ⟨_, mem_interior_iff_mem_nhds.mpr h1⟩
    have hW : fitsBy Δ t p (V m).1 := interior_subset (s := {V : F | fitsBy Δ t p V.1}) hm
    exact ⟨m, hW⟩
  let A (m : ℕ) : Set ((Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) := {p | fitsBy Δ t p (V m).1}
  have hA (m : ℕ) : MeasurableSet (A m) := fitsBy_meas Δ t _
  let N (p : (Fin n → Fin (r + 1)) × (Fin n → Fin d → ℝ)) : ℕ := if h : ∃ m, p ∈ A m then Nat.find h else 0
  have hN : Measurable N := by
    refine measurable_to_countable' fun m => ?_
    have h1 : MeasurableSet {p | ∃ m, p ∈ A m} := by
      have : {p | ∃ m, p ∈ A m} = ⋃ m, A m := by ext p; simp
      rw [this]; exact MeasurableSet.iUnion hA
    have h2 : N ⁻¹' {m} = ({p | ∃ m, p ∈ A m} ∩ (A m ∩ ⋂ j ∈ Finset.range m, (A j)ᶜ)) ∪ ({p | ∃ m, p ∈ A m}ᶜ ∩ {_p | m = 0}) := by
      ext p
      by_cases h : ∃ m, p ∈ A m
      · have e : N p = Nat.find h := dif_pos h
        rw [mem_preimage, mem_singleton_iff, e, Nat.find_eq_iff]
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq, h, true_and, mem_compl_iff,
          not_true_eq_false, false_and, or_false, mem_iInter, Finset.mem_range]
      · have e : N p = 0 := dif_neg h
        rw [mem_preimage, mem_singleton_iff, e]
        simp only [mem_union, mem_inter_iff, mem_ofPred_eq, h, false_and, false_or, mem_compl_iff,
          not_false_eq_true, true_and]
        exact eq_comm
    rw [h2]
    exact (h1.inter ((hA m).inter (Finset.measurableSet_biInter _ fun j _ => (hA j).compl))).union (h1.compl.inter (MeasurableSet.const _))
  refine ⟨fun p => (V (N p)).1, (measurable_from_top (f := fun m => (V m).1)).comp hN, fun p => (V (N p)).2, fun p hp => ?_⟩
  have h := hex p hp
  have h1 : N p = Nat.find h := dif_pos h
  show fitsBy Δ t p (V (N p)).1
  rw [h1]; exact Nat.find_spec h

variable (hr : 0 < r) (W : Systems r (coin r)) {n d : ℕ → ℕ} [∀ k, NeZero (n k)]
  [∀ k, MeasurableSpace (Matrix (Fin (d k)) (Fin r) ℝ)] [∀ k, BorelSpace (Matrix (Fin (d k)) (Fin r) ℝ)]
  {σ : ∀ k, Measure (Matrix (Fin (d k)) (Fin r) ℝ)} [∀ k, IsProbabilityMeasure (σ k)]
  {c α u : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k) (hα : 0 < α)
  (hd : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α)) (hu : u ^ 2 = α⁻¹) (hu0 : 0 < u) (hσ : ∀ k, Projection.Rotation.Invariant (σ k))
  (formula_holds : PressureFormula (r := r) (n := n) (d := d) σ α)
include hc hn hα hd hu hu0 hσ formula_holds

/-- **Theorem 1, unrestricted fitting.** Let `d / n → u²`. If `u²` is below the threshold, there is a
positive loss that no choice of frames reaches, with probability tending to one. If it is above, one measurable
procedure fits margin `t` on every row with probability tending to one. The pressure formula of the
projection pursuit paper is the only assumption that is not proved. -/
theorem unrestricted (t : ℝ) :
    (u ^ 2 < deltaAll Δ hr W t → ∃ ε > 0, Tendsto (fun k => dataLaw r (n k) (d k)
      {p | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ shortfall Δ t p.1 p.2 U ≤ ε}) atTop (𝓝 0)) ∧
    (deltaAll Δ hr W t < u ^ 2 → ∃ Q : ∀ k, (Fin (n k) → Fin (r + 1)) × (Fin (n k) → Fin (d k) → ℝ) → Matrix (Fin (d k)) (Fin r) ℝ,
      (∀ k, Measurable (Q k)) ∧ (∀ k p, (Q k p)ᵀ * Q k p = 1) ∧
      Tendsto (fun k => dataLaw r (n k) (d k) {p | fitsBy Δ t p (Q k p)}) atTop (𝓝 1)) := by
  refine ⟨loss_below Δ hr W hc hn hα hd hu hσ formula_holds, fun h => ?_⟩
  obtain ⟨s, hs1, hs2⟩ : ∃ s, t < s ∧ deltaAll Δ hr W s < u ^ 2 := by
    have h1 := ((deltaAll_curve Δ hr W).1.tendsto t).eventually (gt_mem_nhds h)
    obtain ⟨e, he, h2⟩ := Metric.eventually_nhds_iff.mp h1
    exact ⟨t + e / 2, by linarith, h2 (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)⟩
  choose Q hQ1 hQ2 hQ3 using fun k => choice Δ (n := n k) (d := d k) (hσ k).frame.exists hs1
  refine ⟨Q, hQ1, hQ2, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le (fit_above Δ hr W hc hn hα hd hu hu0 hσ formula_holds hs2) tendsto_const_nhds
    (fun k => measure_mono fun p hp => hQ3 k p hp) fun k => prob_le_one
end Multi
#print axioms Multi.choice
#print axioms Multi.unrestricted
