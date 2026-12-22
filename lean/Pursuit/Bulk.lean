import Pursuit.Kernels
import Pursuit.NewReplica
import Pursuit.Ultrametric
import Pursuit.ClockArray
import Mathlib.Topology.ContinuousMap.Polynomial
import Mathlib.Topology.ContinuousMap.Weierstrass
/-! **Lemma 3, limit arrays.** An exchangeable array of matrix overlaps and tree overlaps that
has the insertion identity for a countable family of positive kernels has the identity for
every continuous function of the block. Its scalar overlaps are ultrametric and its matrix
overlaps are positive semidefinite, so it is one of the synchronized arrays `Old`. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Projection.Clock.Bulk
open Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)]
  [SecondCountableTopology (Mat ι)]

/-- Names of the kernels: the tree overlap, and real parts of powers of complex quadratic forms. -/
abbrev Name (ι : Type) := Option ((ι → ℚ) × (ι → ℚ) × ℕ)

/-- The kernels. -/
def base : Name ι → Block ι → ℝ
  | none => fun z => z.2
  | some q => fun z => (form (rat q.1) (rat q.2.1) z.1 ^ q.2.2).re

omit [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem base_cont (k : Name ι) : Continuous (base k) := by
  cases k with
  | none => exact continuous_snd
  | some q =>
    have d : Continuous fun z : Block ι => ((rat q.1, rat q.2.1), z.1) := continuous_const.prodMk continuous_fst
    have c : Continuous fun z : Block ι => form (rat q.1) (rat q.2.1) z.1 := form_cont.comp d
    exact Complex.continuous_re.comp (c.pow q.2.2)

/-- The kernels as continuous functions. -/
def cbase (k : Name ι) : C(Block ι, ℝ) := ⟨base k, base_cont k⟩

/-- Finite products of kernels. They are again positive kernels. -/
def mono (l : List (Name ι)) : C(Block ι, ℝ) := (l.map cbase).prod

/-- **Exact properties of an overlap array.** The finite systems have them, and so do their limits. -/
structure Shape (Q : Measure (Sheet (Block ι))) : Prop where
  perm : ∀ e : Equiv.Perm ℕ, MeasurePreserving (fun (R : Sheet (Block ι)) i j => R (e i) (e j)) Q Q
  unit : ∀ᵐ R ∂Q, ∀ i, R i i = (1, 1)
  frame : ∀ᵐ R ∂Q, Frame fun i j => (R i j).1
  tree : ∀ᵐ R ∂Q, (∀ i j, (R j i).2 = (R i j).2) ∧ Pos fun i j => (R i j).2
  box : ∀ᵐ R ∂Q, ∀ i j, ‖(R i j).1‖ ≤ 1 ∧ |(R i j).2| ≤ 1

/-- **Hypotheses on the law of a limit array**: the exact properties, and the identity for each
product of kernels. -/
structure Sync (Q : Measure (Sheet (Block ι))) : Prop extends Shape Q where
  rule : ∀ l : List (Name ι), Fresh Q (mono l)

variable {Q : Measure (Sheet (Block ι))} [IsProbabilityMeasure Q]

/-- The law of one overlap of two different replicas. -/
def edge (Q : Measure (Sheet (Block ι))) : Measure (Block ι) := Q.map fun R => R 0 1

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
instance : IsProbabilityMeasure (edge Q) := Measure.isProbabilityMeasure_map (at_meas 0 1).aemeasurable

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] [IsProbabilityMeasure Q] in
theorem Sync.edges (h : Sync Q) {i j : ℕ} (hij : i ≠ j) : MeasurePreserving (fun R : Sheet (Block ι) => R i j) Q (edge Q) := by
  obtain ⟨k, hk⟩ : ∃ k, k ≠ i ∧ k ≠ j := ⟨i + j + 1, by omega, by omega⟩
  obtain ⟨e, rfl, rfl, -⟩ := Twin.triple_perm hij hk.1.symm hk.2.symm
  exact (⟨at_meas 0 1, rfl⟩ : MeasurePreserving (fun R : Sheet (Block ι) => R 0 1) Q (edge Q)).comp (h.perm e)

/-- The bounded blocks. -/
def ball : Set (Block ι) := {z | ‖z.1‖ ≤ 1 ∧ |z.2| ≤ 1}

omit [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem ball_compact : IsCompact (ball (ι := ι)) := by
  have : ProperSpace (Mat ι) := FiniteDimensional.proper ℝ _
  have e : ball (ι := ι) = Metric.closedBall 0 1 ×ˢ Metric.closedBall 0 1 := by
    ext z; simp [ball, Metric.mem_closedBall, dist_zero_right]
  rw [e]
  exact (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] [IsProbabilityMeasure Q] in
theorem Sync.inside (h : Sync Q) : Inside Q (ball (ι := ι)) := h.box.mono fun _ hR i j _ => hR i j

/-- The algebra made by the kernels has the identity. -/
theorem Sync.algebra (h : Sync Q) {φ : C(Block ι, ℝ)} (hφ : φ ∈ Algebra.adjoin ℝ (range (cbase (ι := ι)))) : Fresh Q φ := by
  have h1 : Subalgebra.toSubmodule (Algebra.adjoin ℝ (range (cbase (ι := ι)))) ≤ h.inside.space ball_compact := by
    rw [Algebra.adjoin_eq_span, Submodule.span_le]
    intro g hg
    obtain ⟨l, hl, rfl⟩ := Submonoid.exists_list_of_mem_closure hg
    obtain ⟨m, rfl⟩ : ∃ m : List (Name ι), l = m.map cbase := by
      clear hg
      induction l with
      | nil => exact ⟨[], rfl⟩
      | cons a l ih =>
        obtain ⟨k, rfl⟩ := hl a List.mem_cons_self
        obtain ⟨m, rfl⟩ := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
        exact ⟨k :: m, rfl⟩
    exact h.rule m
  exact h1 hφ

/-- A continuous function of one kernel has the identity. -/
theorem Sync.probe (h : Sync Q) (k : Name ι) {ψ : ℝ → ℝ} (hψ : Continuous ψ) : Fresh Q fun z => ψ (base k z) := by
  refine Fresh.close h.inside ball_compact (hψ.comp (base_cont k)) fun ε hε => ?_
  obtain ⟨C, hC⟩ := ball_compact.exists_bound_of_continuousOn (base_cont k).continuousOn
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-C) C ψ hψ.continuousOn ε hε
  refine ⟨Polynomial.aeval (cbase k) P, (Polynomial.aeval (cbase k) P).continuous, h.algebra ?_, fun z hz => ?_⟩
  · have h1 : ({cbase k} : Set C(Block ι, ℝ)) ⊆ range (cbase (ι := ι)) := singleton_subset_iff.mpr (mem_range_self k)
    exact Algebra.adjoin_mono h1 (Polynomial.aeval_mem_adjoin_singleton ℝ (cbase k))
  · rw [Polynomial.aeval_continuousMap_apply]
    exact (hP _ (abs_le.mp (hC z hz))).le

/-- Scalar probes: symmetric functions of a block that give positive kernels. -/
structure Probe (T : Block ι → ℝ) : Prop where
  cont : Continuous T
  flip : ∀ z : Block ι, T (z.1ᵀ, z.2) = T z
  pos : ∀ R : Sheet (Block ι), Frame (fun i j => (R i j).1) → Pos (fun i j => (R i j).2) → Pos fun i j => T (R i j)

/-- The scalar table of a probe. -/
def table (T : Block ι → ℝ) (R : Sheet (Block ι)) : Table := fun i j => T (R i j)

omit [Fintype ι] [DecidableEq ι] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem table_meas {T : Block ι → ℝ} (hT : Measurable T) : Measurable (table T) :=
  measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hT.comp (at_meas i j)

/-- The scalar tables have the properties used for ultrametricity. -/
theorem Sync.replicas (h : Sync Q) {T : Block ι → ℝ} (hT : Probe T) (H : ∀ ψ : ℝ → ℝ, Continuous ψ → Fresh Q fun z => ψ (T z)) :
    Twin.Replicas (Q.map (table T)) ((edge Q).map T) (T (1, 1)) := by
  have mT : Measurable (table T) := table_meas hT.cont.measurable
  refine ⟨fun e => ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · exact measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => Twin.entry_meas (e i) (e j)
  · rw [Measure.map_map (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => Twin.entry_meas (e i) (e j)) mT]
    conv_rhs => rw [← (h.perm e).map_eq, Measure.map_map mT (h.perm e).measurable]
    rfl
  · refine (ae_map_iff mT.aemeasurable ?_).mpr (h.unit.mono fun R hR i => congrArg T (hR i))
    simp only [ofPred_forall]
    exact .iInter fun i => measurableSet_eq_fun (Twin.entry_meas i i) measurable_const
  · refine (ae_map_iff mT.aemeasurable ?_).mpr ?_
    · simp only [ofPred_forall]
      exact .iInter fun i => .iInter fun j => measurableSet_eq_fun (Twin.entry_meas i j) (Twin.entry_meas j i)
    · filter_upwards [h.frame, h.tree] with R h1 h2 i j
      have e : R i j = ((R j i).1ᵀ, (R j i).2) := Prod.ext (h1.flip j i) (h2.1 j i)
      change T (R i j) = T (R j i)
      rw [e, hT.flip]
  · refine (ae_map_iff mT.aemeasurable ?_).mpr ?_
    · have : IsClosed {y : Table | ∀ (n : ℕ) (x : ℕ → ℝ), 0 ≤ ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * y i j} := by
        simp only [ofPred_forall]
        exact isClosed_iInter fun n => isClosed_iInter fun x => isClosed_le continuous_const (by fun_prop)
      exact this.measurableSet
    · filter_upwards [h.frame, h.tree] with R h1 h2 using hT.pos R h1 h2.2
  · intro n A hA i E hE
    have mA : Measurable fun (p : Fin n × Fin n → Block ι) z => T (p z) :=
      measurable_pi_lambda _ fun z => hT.cont.measurable.comp (measurable_pi_apply z)
    have h1 := event (Q := Q) hT.cont (fun ψ => H ψ ψ.continuous) i (mA hA) hE
    have hz (j : Fin n) : Measurable fun z : Square n => z (i, j) := measurable_pi_apply _
    have ev {S : Set Table} (hS : MeasurableSet S) : (Q.map (table T)) S = Q (table T ⁻¹' S) := Measure.map_apply mT hS
    have hB (j : Fin n) : MeasurableSet (A ∩ {z | z (i, j) ∈ E}) := hA.inter (hz j hE)
    have hS : MeasurableSet {y : Table | cut n y ∈ A ∧ y i n ∈ E} := (Twin.cut_meas n hA).inter (Twin.entry_meas i n hE)
    rw [ev hS]
    simp only [sectionMass]
    rw [Measure.map_apply (Twin.cut_meas n) hA, ev (Twin.cut_meas n hA), Measure.map_apply hT.cont.measurable hE, edge,
      Measure.map_apply (at_meas 0 1) (hT.cont.measurable hE)]
    refine h1.trans (congrArg₂ _ rfl (Finset.sum_congr rfl fun j _ => ?_))
    by_cases hj : i = j
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, Measure.map_apply (Twin.cut_meas n) (hB j), ev (Twin.cut_meas n (hB j))]
      rfl

omit [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem base_probe (k : Name ι) : Probe (base k) := by
  refine ⟨base_cont k, fun z => ?_, fun R h1 h2 => ?_⟩
  · cases k with
    | none => rfl
    | some q => simp only [base]; rw [form_flip, ← star_pow]; rfl
  · cases k with
    | none => exact h2
    | some q => exact h1.form _ _ _

/-- **The matrix overlaps are positive semidefinite.** -/
theorem Sync.powers (h : Sync Q) : ∀ᵐ z ∂edge Q, Powers z.1 := by
  have h1 : ∀ k : Name ι, ∀ᵐ z ∂edge Q, 0 ≤ base k z := by
    intro k
    have h2 := (h.replicas (base_probe k) fun ψ hψ => h.probe k hψ)
    have : IsProbabilityMeasure (Q.map (table (base k))) :=
      Measure.isProbabilityMeasure_map (table_meas (base_cont k).measurable).aemeasurable
    have h3 := ae_of_ae_map (table_meas (base_cont k).measurable).aemeasurable h2.nonneg
    exact (ae_map_iff (at_meas 0 1).aemeasurable (measurableSet_le measurable_const (base_cont k).measurable)).mpr h3
  filter_upwards [ae_all_iff.mpr h1] with z hz
  exact powers_rat fun x y p => hz (some (x, y, p))

/-- The positive semidefinite bounded blocks. -/
def cone : Set (Block ι) := ball ∩ {z | Powers z.1}

omit [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem cone_compact : IsCompact (cone (ι := ι)) := ball_compact.inter_right (powers_closed.preimage continuous_fst)

theorem Sync.cone (h : Sync Q) : Inside Q (cone (ι := ι)) := by
  have h1 : ∀ i j : ℕ, i ≠ j → ∀ᵐ R ∂Q, Powers (R i j).1 := fun i j hij => (h.edges hij).quasiMeasurePreserving.ae h.powers
  have h2 : ∀ᵐ R ∂Q, ∀ i j : ℕ, i ≠ j → Powers (R i j).1 := by
    refine ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
    by_cases hij : i = j
    · exact Eventually.of_forall fun _ k => absurd hij k
    · exact (h1 i j hij).mono fun _ k _ => k
  filter_upwards [h.box, h2] with R a b i j hij using ⟨a i j, b i j hij⟩

/-- **The identity holds for every continuous function of the block.** -/
theorem Sync.all (h : Sync Q) {φ : Block ι → ℝ} (hφ : Continuous φ) : Fresh Q φ := by
  refine Fresh.close h.cone cone_compact hφ fun ε hε => ?_
  have cs : CompactSpace (Bulk.cone (ι := ι)) := isCompact_iff_compactSpace.mp cone_compact
  let r : C(Block ι, ℝ) →ₐ[ℝ] C(Bulk.cone (ι := ι), ℝ) := ContinuousMap.compRightAlgHom ℝ ℝ ⟨Subtype.val, continuous_subtype_val⟩
  have sep : ((Algebra.adjoin ℝ (range (cbase (ι := ι)))).map r).SeparatesPoints := by
    intro z w hzw
    have key : ∃ k : Name ι, base k z.1 ≠ base k w.1 := by
      by_contra! H
      refine hzw (Subtype.ext (Prod.ext ?_ (H none)))
      refine quad_sep z.2.2.psd w.2.2.psd fun q => ?_
      have := H (some (q, 0, 1))
      have z0 : rat (0 : ι → ℚ) = 0 := by ext; simp [rat]
      simpa [base, z0, form, quad] using this
    obtain ⟨k, hk⟩ := key
    exact ⟨r (cbase k), ⟨r (cbase k), ⟨cbase k, Algebra.subset_adjoin ⟨k, rfl⟩, rfl⟩, rfl⟩, hk⟩
  obtain ⟨⟨g, hg⟩, hb⟩ := ContinuousMap.exists_mem_subalgebra_near_continuous_of_separatesPoints _ sep
    (fun z : Bulk.cone (ι := ι) => φ z.1) (hφ.comp continuous_subtype_val) ε hε
  obtain ⟨a, ha, rfl⟩ := Subalgebra.mem_map.mp hg
  exact ⟨a, a.continuous, h.algebra ha, fun z hz => (hb ⟨z, hz⟩).le⟩

/-- All probes are ultrametric. -/
theorem Sync.similar (h : Sync Q) {T : Block ι → ℝ} (hT : Probe T) : ∀ᵐ R ∂Q, Similarity (table T R) (T (1, 1)) := by
  have mT := table_meas hT.cont.measurable
  have : IsProbabilityMeasure (Q.map (table T)) := Measure.isProbabilityMeasure_map mT.aemeasurable
  exact ae_of_ae_map mT.aemeasurable (h.replicas hT fun ψ hψ => h.all (hψ.comp hT.cont)).similarity

omit [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem read_probe (i : Option (Vec ι)) : Probe (read i) := by
  refine ⟨read_cont i, fun z => ?_, fun R h1 h2 => ?_⟩
  · cases i with
    | none => rfl
    | some x => exact quad_flip x z.1
  · cases i with
    | none => exact h2
    | some x => exact h1.quad x

omit [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem Probe.average {S T : Block ι → ℝ} (hS : Probe S) (hT : Probe T) : Probe fun z => (S z + T z) / 2 := by
  refine ⟨(hS.cont.add hT.cont).div_const 2, fun z => by rw [hS.flip, hT.flip], fun R h1 h2 => ?_⟩
  have := ((hS.pos R h1 h2).add (hT.pos R h1 h2)).scale (c := 1 / 2) (by norm_num)
  intro n x
  refine (this n x).trans (le_of_eq (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring))

omit [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem trace_quad (B : Mat ι) : B.trace = ∑ k, quad (Pi.single k 1) B := by
  simp [Matrix.trace, quad]

omit [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem rank_probe : Probe (rankValue (ι := ι)) := by
  refine ⟨(continuous_fst.matrix_trace).add continuous_snd, fun z => ?_, fun R h1 h2 => ?_⟩
  · simp [rankValue, Matrix.trace_transpose]
  · have h3 : Pos fun i j => ∑ k, quad (Pi.single k 1) (R i j).1 := Pos.sum _ fun k _ => h1.quad _
    have h4 := h3.add h2
    simpa only [rankValue, trace_quad] using h4

omit [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem rank_one : rankValue ((1 : Mat ι), (1 : ℝ)) = Fintype.card ι + 1 := by simp [rankValue, Matrix.trace_one]

omit [SecondCountableTopology (Mat ι)] [IsProbabilityMeasure Q] in
/-- An overlap of two replicas is below the overlap of a replica with itself. -/
theorem Sync.cap (h : Sync Q) (x : Vec ι) : ∀ᵐ z ∂edge Q, quad x z.1 ≤ quad x 1 := by
  refine (ae_map_iff (at_meas 0 1).aemeasurable (measurableSet_le (read_cont (some x)).measurable measurable_const)).mpr ?_
  filter_upwards [h.frame, h.unit] with R h1 h2
  have h3 := h1.quad x 2 fun k => if k = 0 then 1 else -1
  have h4 : quad x (R 1 0).1 = quad x (R 0 1).1 := by rw [h1.flip 0 1, quad_flip]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, if_true, one_ne_zero, if_false, h2, h4] at h3
  change quad x (R 0 1).1 ≤ quad x 1
  linarith

omit [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] [IsProbabilityMeasure Q] in
theorem Sync.edge_box (h : Sync Q) (hm : MeasurableSet (ball (ι := ι))) : ∀ᵐ z ∂edge Q, z ∈ ball (ι := ι) :=
  (ae_map_iff (at_meas 0 1).aemeasurable hm).mpr (h.box.mono fun _ hR => hR 0 1)

/-- The joint identity for two edges with a common replica. -/
theorem Sync.pair (h : Sync Q) : PairRule Q (edge Q) (fun R => R 0 1) (fun R => R 0 2) := by
  refine ⟨at_meas 0 1, at_meas 0 2, fun A B hA hB => ?_⟩
  have hz : Measurable fun p : Fin 2 × Fin 2 → Block ι => p (0, 1) := measurable_pi_apply _
  have h1 := event (Q := Q) (T := id) continuous_id (fun ψ => h.all ψ.continuous) (n := 2) 0 (hz hA) hB
  rw [Fin.sum_univ_two, if_pos rfl, if_neg (by decide), zero_add] at h1
  rw [edge, Measure.map_apply (at_meas 0 1) hA, Measure.map_apply (at_meas 0 1) hB, Measure.map_apply (at_meas 0 1) (hA.inter hB)]
  exact_mod_cast h1

omit [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
theorem ultra_of {y : Table} {c : ℝ} (h : Similarity y c) : Ultra (y 0 1) (y 0 2) (y 1 2) := by
  refine ⟨h.ultr 0 1 2, ?_, ?_⟩
  · have := h.ultr 1 0 2; rwa [h.symm 1 0] at this
  · have := h.ultr 2 0 1; rwa [h.symm 2 0, h.symm 2 1] at this

theorem Sync.scalar (h : Sync Q) : ScalarData Q (edge Q) (fun R => R 0 1) (fun R => R 0 2) (fun R => R 1 2) where
  rule := h.pair
  pos := fun x y n => h.powers.mono fun _ hz => hz x y n
  scalar := fun i => (h.similar (read_probe i)).mono fun _ hR => ultra_of hR
  average := fun i j => (h.similar ((read_probe i).average (read_probe j))).mono fun _ hR => ultra_of hR

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)] [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] in
/-- The insertion rule can be read on any space that carries the array. -/
theorem gg_pull {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {S S' : Ω → Table} {ν : Measure ℝ} {c : ℝ}
    (mS' : Measurable S') (e : S =ᵐ[μ] S') (h : GG (μ.map S) id ν c) : GG μ S' ν c := by
  rw [Measure.map_congr e] at h
  refine ⟨fun n => (Twin.cut_meas n).comp mS', ae_of_ae_map mS'.aemeasurable h.similarity, fun n A hA i E hE => ?_⟩
  have h1 := h.insert n A hA i E hE
  have hS : MeasurableSet {y : Table | panels id n y ∈ A ∧ id y i n ∈ E} := (Twin.cut_meas n hA).inter (Twin.entry_meas i n hE)
  rw [Measure.map_apply mS' hS, Measure.map_map (show Measurable (panels id n) from Twin.cut_meas n) mS'] at h1
  exact h1

/-- **The limit array is synchronized.** -/
theorem Sync.gg (h : Sync Q) : GG Q (scored (fun R => R) (Fintype.card ι + 1)) ((edge Q).map rankValue) (Fintype.card ι + 1) := by
  have mT := table_meas (ι := ι) rank_probe.cont.measurable
  have : IsProbabilityMeasure (Q.map (table (rankValue (ι := ι)))) := Measure.isProbabilityMeasure_map mT.aemeasurable
  have h1 := (h.replicas rank_probe fun ψ hψ => h.all (hψ.comp rank_probe.cont)).gg
  rw [rank_one] at h1
  refine gg_pull (S := table rankValue) ?_ ?_ h1
  · refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
    unfold scored
    split_ifs
    · exact measurable_const
    · exact rank_probe.cont.measurable.comp (at_meas i j)
  · filter_upwards [h.unit] with R hR
    funext i j
    simp only [table, scored]
    split_ifs with hij
    · rw [hij, hR, rank_one]
    · rfl

/-- **Lemma 3 for limits: every such array is a synchronized array.** -/
def Sync.old (h : Sync Q) : Old ι where
  Ω := Sheet (Block ι)
  μ := Q
  R := fun R => R
  ν := edge Q
  edge := fun _ _ hij => h.edges hij
  compact := by
    refine ball_compact.of_isClosed_subset Measure.isClosed_support (Measure.support_subset_of_isClosed ball_compact.isClosed ?_)
    exact h.edge_box ball_compact.isClosed.measurableSet
  contraction := h.cap
  scalar := h.scalar
  c := Fintype.card ι + 1
  bound := by
    have h1 : ∀ᵐ z ∂edge Q, ∀ k : ι, quad (Pi.single k 1) z.1 ≤ quad (Pi.single k 1) (1 : Mat ι) := ae_all_iff.mpr fun k => h.cap _
    filter_upwards [h1, h.edge_box ball_compact.isClosed.measurableSet] with z hz hb
    rw [← rank_one (ι := ι)]
    unfold rankValue
    rw [trace_quad, trace_quad]
    exact add_le_add (Finset.sum_le_sum fun k _ => hz k) (abs_le.mp hb.2).2
  gg := h.gg
end Projection.Clock.Bulk
#print axioms Projection.Clock.Bulk.Sync.powers
#print axioms Projection.Clock.Bulk.Sync.all
#print axioms Projection.Clock.Bulk.Sync.old
