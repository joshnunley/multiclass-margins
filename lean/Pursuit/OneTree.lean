import Pursuit.BushPush
import Pursuit.StirDefect
import Mathlib.Order.Filter.AtTopBot.CountablyGenerated
/-! **One tree for all sizes, and one common subsequence for all errors.** -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

/-- Independent coordinates split into two independent groups. -/
theorem split_law {ι ι' : Type} (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' => ℝ) (Measure.infinitePi fun _ => μ)
      ((Measure.infinitePi fun _ : ι => μ).prod (Measure.infinitePi fun _ : ι' => μ)) := by
  classical
  refine MeasurePreserving.symm (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' => ℝ).symm ⟨(MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' => ℝ).symm.measurable, ?_⟩
  refine Measure.eq_infinitePi _ fun S t ht => ?_
  rw [Measure.map_apply (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' => ℝ).symm.measurable (.pi S.countable_toSet fun i _ => ht i)]
  have e : (MeasurableEquiv.sumPiEquivProdPi fun _ : ι ⊕ ι' => ℝ).symm ⁻¹' ((S : Set (ι ⊕ ι')).pi t) =
      ((S.toLeft : Set ι).pi fun i => t (.inl i)) ×ˢ ((S.toRight : Set ι').pi fun i => t (.inr i)) := by
    ext z
    simp only [mem_preimage, Set.mem_pi, mem_prod, Finset.mem_coe, Finset.mem_toLeft, Finset.mem_toRight]
    constructor
    · intro h; exact ⟨fun i hi => h (.inl i) hi, fun i hi => h (.inr i) hi⟩
    · rintro ⟨h, h'⟩ (i | i) hi
      · exact h i hi
      · exact h' i hi
  rw [e, Measure.prod_prod, Measure.infinitePi_pi _ fun i _ => ht _, Measure.infinitePi_pi _ fun i _ => ht _]
  conv_rhs => rw [← Finset.toLeft_disjSum_toRight (u := S), Finset.prod_disjSum]

/-- Infinitely many Gaussian marks contain any finite number of them. -/
theorem exists_marks (ι : Type) [Fintype ι] : ∃ e : (ℕ → ℝ) ≃ᵐ (ι → ℝ) × (ℕ → ℝ),
    MeasurePreserving e (Measure.infinitePi fun _ => gaussianReal 0 1) ((gauss ι).prod (Measure.infinitePi fun _ => gaussianReal 0 1)) := by
  obtain ⟨q⟩ : Nonempty (ℕ ≃ ι ⊕ ℕ) := by
    have : Countable ι := Finite.to_countable
    have : Infinite (ι ⊕ ℕ) := inferInstance
    exact nonempty_equiv_of_countable
  have a : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ℕ => ℝ) q) (Measure.infinitePi fun _ => gaussianReal 0 1) (Measure.infinitePi fun _ => gaussianReal 0 1) :=
    ⟨MeasurableEquiv.measurable _, Measure.infinitePi_map_piCongrLeft (fun _ : ι ⊕ ℕ => gaussianReal 0 1) q⟩
  have b := split_law (ι := ι) (ι' := ℕ) (gaussianReal 0 1)
  have eg : (Measure.infinitePi fun _ : ι => gaussianReal 0 1) = gauss ι := Measure.infinitePi_eq_pi _
  rw [eg] at b
  exact ⟨(MeasurableEquiv.piCongrLeft (fun _ : ι ⊕ ℕ => ℝ) q).trans (MeasurableEquiv.sumPiEquivProdPi fun _ => ℝ), b.comp a⟩

variable {k : ℕ} {s : Fin k → ℝ}

/-- **Trees with finitely many Gaussian marks at each node, with a common bound for their masses.** -/
theorem exists_trees (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) :
    ∃ C : ℝ, ∃ l : ℝ, ∀ (ι : Type) [Fintype ι], ∃ c : Bush (gauss ι) k s, c.noise = C ∧ c.lift = l := by
  obtain ⟨c⟩ := Bush.exists_bush (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) k s h0 h1 hm
  refine ⟨c.noise, c.lift, fun ι _ => ?_⟩
  obtain ⟨e, he⟩ := exists_marks ι
  exact ⟨c.push h0 e he, rfl, rfl⟩

/-- **A common subsequence.** Errors whose means tend to zero tend to zero almost everywhere along one
subsequence, for countably many errors at once. -/
theorem common_subsequence {W : Type} [MeasurableSpace W] {μ : Measure W} {err : ℕ → ℕ → W → ℝ≥0∞} (hm : ∀ e n, Measurable (err e n))
    (h : ∀ e, Tendsto (fun n => ∫⁻ w, err e n w ∂μ) atTop (𝓝 0)) (f : ℕ → ℕ) (hf : StrictMono f) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ᵐ w ∂μ, ∀ e, Tendsto (fun n => err e (f (g n)) w) atTop (𝓝 0) := by
  have half (n : ℕ) : (0:ℝ≥0∞) < 2⁻¹ ^ n := ENNReal.pow_pos (by simp) n
  have ev (n : ℕ) : ∀ᶠ m in atTop, ∀ e ∈ Finset.range (n + 1), ∫⁻ w, err e (f m) w ∂μ < 2⁻¹ ^ n :=
    (Finset.eventually_all _).mpr fun e _ => ((h e).comp hf.tendsto_atTop).eventually (gt_mem_nhds (half n))
  obtain ⟨g, hg, hs⟩ := extraction_forall_of_eventually ev
  refine ⟨g, hg, ae_all_iff.mpr fun e => ?_⟩
  have fin : ∑' n, ∫⁻ w, err e (f (g (n + e))) w ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top (b := ∑' n : ℕ, (2⁻¹ : ℝ≥0∞) ^ n) (by rw [ENNReal.tsum_geometric]; simp) (ENNReal.tsum_le_tsum fun n => ?_)
    refine (hs (n + e) e (Finset.mem_range.mpr (by omega))).le.trans ?_
    exact pow_le_pow_right_of_le_one' (by simp) (Nat.le_add_right n e)
  rw [← lintegral_tsum fun n => (hm e _).aemeasurable] at fin
  filter_upwards [ae_lt_top (Measurable.tsum fun n => hm e _) fin] with w hw
  exact (tendsto_add_atTop_iff_nat e).mp (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hw.ne)
end Projection.Gibbs
#print axioms Projection.Gibbs.exists_trees
#print axioms Projection.Gibbs.common_subsequence
