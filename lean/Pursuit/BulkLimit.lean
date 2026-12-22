import Pursuit.Bulk
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
/-! **Lemma 3, passage to the limit.** Laws of overlap arrays whose insertion identities have
errors that tend to zero have convergent subsequences, and every limit is synchronized. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Projection.Clock.Bulk
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)]
  [SecondCountableTopology (Mat ι)]

/-- The error in the insertion identity. -/
def defect (Q : Measure (Sheet (Block ι))) (φ : Block ι → ℝ) {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block ι) →ᵇ ℝ) : ℝ :=
  (n:ℝ) * ∫ R, f (pan n R) * φ (R i n) ∂Q - ((∫ R, f (pan n R) ∂Q) * (∫ R, φ (R 0 1) ∂Q) +
    ∑ j : Fin n, if i = j then 0 else ∫ R, f (pan n R) * φ (R i j) ∂Q)

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem fresh_iff (Q : Measure (Sheet (Block ι))) (φ : Block ι → ℝ) :
    Fresh Q φ ↔ ∀ (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block ι) →ᵇ ℝ), defect Q φ i f = 0 :=
  forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun _ => sub_eq_zero.symm

/-- A continuous function cut off outside the bounded blocks. -/
def clip (φ : C(Block ι, ℝ)) (C : ℝ) : Block ι →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun z => max (-|C|) (min |C| (φ z)))
    (continuous_const.max (continuous_const.min φ.continuous)) |C| fun z => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith [abs_nonneg C]) (min_le_left _ _)⟩

omit [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem clip_eq (φ : C(Block ι, ℝ)) : ∃ C : ℝ, ∀ z ∈ ball (ι := ι), clip φ C z = φ z := by
  obtain ⟨C, hC⟩ := ball_compact.exists_bound_of_continuousOn φ.continuous.continuousOn
  refine ⟨C, fun z hz => ?_⟩
  have h := abs_le.mp ((hC z hz).trans (le_abs_self C))
  change max (-|C|) (min |C| (φ z)) = φ z
  rw [min_eq_right h.2, max_eq_right h.1]

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem defect_clip {Q : Measure (Sheet (Block ι))} (hb : ∀ᵐ R ∂Q, ∀ i j, ‖(R i j).1‖ ≤ 1 ∧ |(R i j).2| ≤ 1) {φ ψ : Block ι → ℝ}
    (h : ∀ z ∈ ball (ι := ι), ψ z = φ z) {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block ι) →ᵇ ℝ) : defect Q ψ i f = defect Q φ i f := by
  have e (j k : ℕ) : ∫ R, f (pan n R) * ψ (R j k) ∂Q = ∫ R, f (pan n R) * φ (R j k) ∂Q :=
    integral_congr_ae (hb.mono fun R hR => by simp only [h _ (hR j k)])
  have e1 : ∫ R, ψ (R 0 1) ∂Q = ∫ R, φ (R 0 1) ∂Q := integral_congr_ae (hb.mono fun R hR => h _ (hR 0 1))
  simp only [defect, e, e1]

omit [Fintype ι] [DecidableEq ι] in
theorem defect_tendsto {m : ℕ → ProbabilityMeasure (Sheet (Block ι))} {μ : ProbabilityMeasure (Sheet (Block ι))}
    (hm : Tendsto m atTop (𝓝 μ)) (ψ : Block ι →ᵇ ℝ) {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block ι) →ᵇ ℝ) :
    Tendsto (fun k => defect (m k : Measure (Sheet (Block ι))) ψ i f) atTop (𝓝 (defect (μ : Measure (Sheet (Block ι))) ψ i f)) := by
  have w := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hm
  have ca (j k : ℕ) : Continuous fun R : Sheet (Block ι) => R j k := (continuous_apply k).comp (continuous_apply j)
  have cp : Continuous (pan (X := Block ι) n) := continuous_pi fun z => ca z.1 z.2
  have a (j k : ℕ) := w (f.compContinuous ⟨_, cp⟩ * ψ.compContinuous ⟨_, ca j k⟩)
  have b := w (f.compContinuous ⟨_, cp⟩)
  have c := w (ψ.compContinuous ⟨_, ca 0 1⟩)
  refine ((a i n).const_mul (n:ℝ)).sub ((b.mul c).add (tendsto_finsetSum _ fun j _ => ?_))
  by_cases hj : i = j
  · simp [hj]
  · simp only [if_neg hj]; exact a i j

/-- The arrays with the exact properties, apart from the invariance of the law. -/
def exact : Set (Sheet (Block ι)) :=
  {R | ∀ i, R i i = (1, 1)} ∩ {R | Frame fun i j => (R i j).1} ∩
    {R | (∀ i j, (R j i).2 = (R i j).2) ∧ Pos fun i j => (R i j).2} ∩ {R | ∀ i j, ‖(R i j).1‖ ≤ 1 ∧ |(R i j).2| ≤ 1}

omit [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem exact_closed : IsClosed (Bulk.exact (ι := ι)) := by
  have ca (j k : ℕ) : Continuous fun R : Sheet (Block ι) => R j k := (continuous_apply k).comp (continuous_apply j)
  have c1 (j k : ℕ) : Continuous fun R : Sheet (Block ι) => (R j k).1 := continuous_fst.comp (ca j k)
  have c2 (j k : ℕ) : Continuous fun R : Sheet (Block ι) => (R j k).2 := continuous_snd.comp (ca j k)
  have a : IsClosed {R : Sheet (Block ι) | ∀ i, R i i = (1, 1)} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_eq (ca i i) continuous_const
  have b : IsClosed {R : Sheet (Block ι) | Frame fun i j => (R i j).1} := by
    have e : {R : Sheet (Block ι) | Frame fun i j => (R i j).1} = {R | ∀ i j, (R j i).1 = ((R i j).1)ᵀ} ∩
        {R | ∀ (n : ℕ) (v : ℕ → Vec ι), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, v i ⬝ᵥ (R i j).1 *ᵥ v j} := by
      ext R; exact ⟨fun h => ⟨h.flip, h.pos⟩, fun h => ⟨h.1, h.2⟩⟩
    rw [e]
    refine IsClosed.inter ?_ ?_
    · simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (c1 j i) (c1 i j).matrix_transpose
    · simp only [ofPred_forall]
      refine isClosed_iInter fun n => isClosed_iInter fun v => isClosed_le continuous_const ?_
      exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
        continuous_const.dotProduct ((c1 i j).matrix_mulVec continuous_const)
  have c : IsClosed {R : Sheet (Block ι) | (∀ i j, (R j i).2 = (R i j).2) ∧ Pos fun i j => (R i j).2} := by
    simp only [Pos, ofPred_and, ofPred_forall]
    refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq (c2 j i) (c2 i j)) ?_
    refine isClosed_iInter fun n => isClosed_iInter fun x => isClosed_le continuous_const ?_
    exact continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => continuous_const.mul (c2 i j)
  have d : IsClosed {R : Sheet (Block ι) | ∀ i j, ‖(R i j).1‖ ≤ 1 ∧ |(R i j).2| ≤ 1} := by
    simp only [ofPred_and, ofPred_forall]
    exact isClosed_iInter fun i => isClosed_iInter fun j =>
      (isClosed_le (c1 i j).norm continuous_const).inter (isClosed_le (c2 i j).abs continuous_const)
  exact ((a.inter b).inter c).inter d

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem Shape.mem {Q : Measure (Sheet (Block ι))} (h : Shape Q) : ∀ᵐ R ∂Q, R ∈ Bulk.exact (ι := ι) := by
  filter_upwards [h.unit, h.frame, h.tree, h.box] with R a b c d using ⟨⟨⟨a, b⟩, c⟩, d⟩

variable {m : ℕ → ProbabilityMeasure (Sheet (Block ι))} {μ : ProbabilityMeasure (Sheet (Block ι))}

/-- The exact properties pass to a limit. -/
theorem Shape.limit (hm : Tendsto m atTop (𝓝 μ)) (h : ∀ k, Shape (m k : Measure (Sheet (Block ι)))) :
    Shape (μ : Measure (Sheet (Block ι))) := by
  have h1 : ∀ᵐ R ∂(μ : Measure (Sheet (Block ι))), R ∈ Bulk.exact (ι := ι) := by
    have s := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hm exact_closed
    have a (k) : (m k : Measure (Sheet (Block ι))) (Bulk.exact (ι := ι)) = 1 :=
      (mem_ae_iff_prob_eq_one exact_closed.measurableSet).mp (h k).mem
    simp_rw [a, limsup_const] at s
    exact (mem_ae_iff_prob_eq_one exact_closed.measurableSet).mpr (le_antisymm prob_le_one s)
  refine ⟨fun e => ?_, h1.mono fun _ hR => hR.1.1.1, h1.mono fun _ hR => hR.1.1.2, h1.mono fun _ hR => hR.1.2, h1.mono fun _ hR => hR.2⟩
  have ce : Continuous fun (R : Sheet (Block ι)) i j => R (e i) (e j) :=
    continuous_pi fun i => continuous_pi fun j => (continuous_apply (e j)).comp (continuous_apply (e i))
  have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm ce
  have s (k) : (m k).map ce.measurable.aemeasurable = m k := Subtype.ext ((h k).perm e).map_eq
  simp_rw [s] at t
  have u := tendsto_nhds_unique t hm
  exact ⟨ce.measurable, congrArg (fun p : ProbabilityMeasure (Sheet (Block ι)) => (p : Measure (Sheet (Block ι)))) u⟩

/-- **Every limit is synchronized.** -/
theorem Sync.limit (hm : Tendsto m atTop (𝓝 μ)) (h : ∀ k, Shape (m k : Measure (Sheet (Block ι))))
    (H : ∀ (l : List (Name ι)) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block ι) →ᵇ ℝ),
      Tendsto (fun k => defect (m k : Measure (Sheet (Block ι))) (mono l) i f) atTop (𝓝 0)) :
    Sync (μ : Measure (Sheet (Block ι))) := by
  have hs := Shape.limit hm h
  refine ⟨hs, fun l => (fresh_iff _ _).mpr fun n i f => ?_⟩
  obtain ⟨C, hC⟩ := clip_eq (mono l)
  have t := defect_tendsto hm (clip (mono l) C) i f
  rw [defect_clip hs.box hC] at t
  exact tendsto_nhds_unique (t.congr fun k => defect_clip (h k).box hC i f) (H l n i f)

/-- **Subsequences converge.** -/
theorem compact (h : ∀ k, Shape (m k : Measure (Sheet (Block ι)))) :
    ∃ μ : ProbabilityMeasure (Sheet (Block ι)), ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (m ∘ φ) atTop (𝓝 μ) := by
  have a : IsCompact (closure (range m)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr
    intro ε _
    refine ⟨univ.pi fun _ => univ.pi fun _ => ball, isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => ball_compact, ?_⟩
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    refine (ae_iff.mp ((h k).box.mono fun R hR => ?_)).le.trans bot_le
    exact fun i _ j _ => hR i j
  obtain ⟨z, _, φ, p, q⟩ := a.tendsto_subseq (x := m) fun k => subset_closure (mem_range_self k)
  exact ⟨z, φ, p, q⟩

omit [Fintype ι] [DecidableEq ι] in
/-- The law of the tree overlap is kept. -/
theorem tree_law (hm : Tendsto m atTop (𝓝 μ)) {ν : Measure ℝ}
    (h : ∀ k, (m k : Measure (Sheet (Block ι))).map (fun R => (R 0 1).2) = ν) :
    (edge (μ : Measure (Sheet (Block ι)))).map Prod.snd = ν := by
  have c : Continuous fun R : Sheet (Block ι) => (R 0 1).2 := continuous_snd.comp ((continuous_apply 1).comp (continuous_apply 0))
  have t := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hm c
  have s (k) : (m k).map c.measurable.aemeasurable = (m 0).map c.measurable.aemeasurable := Subtype.ext ((h k).trans (h 0).symm)
  simp_rw [s] at t
  have u := tendsto_nhds_unique t tendsto_const_nhds
  have e := congrArg (fun p : ProbabilityMeasure ℝ => (p : Measure ℝ)) u
  rw [edge, Measure.map_map measurable_snd (at_meas 0 1)]
  exact e.trans (h 0)
end Projection.Clock.Bulk
#print axioms Projection.Clock.Bulk.Sync.limit
#print axioms Projection.Clock.Bulk.compact
#print axioms Projection.Clock.Bulk.tree_law
