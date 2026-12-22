import Pursuit.RankWindow
/-! Countably many isolating windows cover almost every ordered cloud.
On each window the single-rank and pointwise actions agree. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade.Rank
variable {A : Type} [MeasurableSpace A] {κ : Measure A} [IsProbabilityMeasure κ]
  {s : ℝ} {f : A → A} {μ : Measure (Cloud A)}

def bracket (r : ℚ × ℚ) := Ioo (r.1 : ℝ) (r.2 : ℝ)
def isolate (i : ℕ) (r : ℚ × ℚ) :=
  {z : Cloud A | ∀ j, (z j).2 ∈ bracket r ↔ j = i}

theorem iso_meas (i : ℕ) (r : ℚ × ℚ) : MeasurableSet (isolate (A:=A) i r) := by
  simp only [isolate,ofPred_forall]
  apply MeasurableSet.iInter
  intro j
  by_cases h : j = i
  · simp only [h,iff_true]
    exact (measurable_pi_apply i).snd measurableSet_Ioo
  simp only [h,iff_false]
  exact ((measurable_pi_apply j).snd measurableSet_Ioo).compl

omit [MeasurableSpace A] in
theorem cover (i : ℕ) {z : Cloud A} (h : z ∈ ranked A) : z ∈ ⋃ r, isolate i r := by
  have d : StrictAnti (fun j => (z j).2) := h
  obtain ⟨a,ha,ha'⟩ := exists_rat_btwn (d (Nat.lt_succ_self i))
  have t : ∃ b : ℚ, (z i).2 < b ∧ ∀ j < i, (b:ℝ) < (z j).2 := by
    cases i with
    | zero =>
      obtain ⟨b,hb⟩ := exists_rat_gt (z 0).2
      exact ⟨b,hb,by simp⟩
    | succ k =>
      obtain ⟨b,hb,hb'⟩ := exists_rat_btwn (d (Nat.lt_succ_self k))
      exact ⟨b,hb,fun j hj => hb'.trans_le (d.antitone (Nat.le_of_lt_succ hj))⟩
  obtain ⟨b,hb,hb'⟩ := t
  refine mem_iUnion.mpr ⟨(a,b),fun j => ⟨fun hj => ?_,fun e => e.symm ▸ ⟨ha',hb⟩⟩⟩
  rcases lt_trichotomy j i with l|l|l
  · exact ((hb' j l).not_ge hj.2.le).elim
  · exact l
  exact ((d.antitone (Nat.succ_le_of_lt l)).trans_lt ha).not_ge hj.1.le |>.elim

def single (f : A → A) (i : ℕ) (z : Cloud A) (j : ℕ) :=
  (if j = i then f (z j).1 else (z j).1,(z j).2)

theorem single_meas (hf : Measurable f) (i : ℕ) : Measurable (single f i) := by
  apply measurable_pi_lambda
  intro j
  by_cases h : j = i
  · simpa only [single,h,ite_true,Function.comp_def] using (hf.comp (measurable_pi_apply i).fst).prodMk
      (measurable_pi_apply i).snd
  simpa [single,h] using (measurable_pi_apply (X:=fun _ : ℕ => A × ℝ) j)

variable [StandardBorelSpace A] [Nonempty A] [IsProbabilityMeasure μ]
theorem single_mp (hs : 0 < s) (hp : Process s κ μ) (hf : MeasurePreserving f κ κ)
    (i : ℕ) : MeasurePreserving (single f i) μ μ := by
  have m := single_meas hf.measurable i
  have k : ∀ᵐ z ∂μ, z ∈ ⋃ r, isolate i r := hp.sorted.mono fun _ => cover i
  have b : ∀ᵐ z ∂μ.map (single f i), z ∈ ⋃ r, isolate i r := by
    refine (ae_map_iff m.aemeasurable (MeasurableSet.iUnion (iso_meas i))).mpr ?_
    filter_upwards [k] with z hz
    obtain ⟨r,hr⟩ := mem_iUnion.mp hz
    exact mem_iUnion.mpr ⟨r,hr⟩
  refine ⟨m,?_⟩
  rw [← Measure.restrict_eq_self_of_ae_mem b]
  refine Eq.trans ?_ (Measure.restrict_eq_self_of_ae_mem k)
  apply Measure.restrict_iUnion_congr.mpr
  intro r
  have q := shift_mp hs hp hf (show MeasurableSet (bracket r) from measurableSet_Ioo)
  have e : μ.restrict (isolate i r) = (μ.map (shiftAll f (bracket r))).restrict (isolate i r) :=
    congrArg (fun m => Measure.restrict m (isolate i r)) q.map_eq.symm
  refine Eq.trans ?_ e.symm
  rw [Measure.restrict_map m (iso_meas _ _),Measure.restrict_map q.measurable (iso_meas _ _)]
  change (μ.restrict (isolate i r)).map (single f i) =
    (μ.restrict (isolate i r)).map (shiftAll f (bracket r))
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem (iso_meas i r)] with z hz
  funext j
  simp [single,shiftAll,window,adjust,hz j]

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.cover
#print axioms Projection.Cascade.Rank.single_mp
