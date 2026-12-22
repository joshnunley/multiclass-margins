import Pursuit.StirMiss
/-! **The overlap array of a finite system.** It has the exact properties of `Shape`, and the defect
of its insertion identity for each kernel is at most the error of the corresponding perturbation. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign Projection.Ordered

variable {ι : Type} [Fintype ι] {k : ℕ} {s : Fin k → ℝ} {Y : Type} [MeasurableSpace Y] {M : ℕ} {U : Type} [MeasurableSpace U] {J : Type} [Fintype J] [DecidableEq J]
  {r : Type} [Fintype r] [DecidableEq r] {N : ℕ}

/-- The states are frames, and the perturbations have the listed kernels, each with its own size. -/
structure Framed (S : Stir ι k Y M U J) (s : Fin k → ℝ) (r : Type) [Fintype r] [DecidableEq r] (N : ℕ) where
  F : U → Matrix (Fin N) r ℝ
  F_meas : ∀ a i, Measurable fun u => F u a i
  unit : ∀ u, (F u)ᵀ * F u = 1
  l : J → List (Name r)
  w : J → ℝ
  w_pos : ∀ j, 0 < w j
  kern : ∀ j d, d ≤ k → ∀ u u', meet d (S.t j u) (S.t j u') = w j * mono (l j) (overlap (F u) (F u'), code s d)

/-- The block of two leaves with states. -/
def cell (c : Bush (gauss ι) k s) (F : U → Matrix (Fin N) r ℝ) (z z' : c.J × U) : Block r := (overlap (F z.2) (F z'.2), code s (c.dist z.1 z'.1))

omit [DecidableEq r] in
theorem cell_meas [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)] (c : Bush (gauss ι) k s) {F : U → Matrix (Fin N) r ℝ} (hF : ∀ a i, Measurable fun u => F u a i) : Measurable (Function.uncurry (cell c F)) := by
  have a : Measurable fun q : (c.J × U) × (c.J × U) => overlap (F q.1.2) (F q.2.2) := by
    have e : Measurable fun q : (c.J × U) × (c.J × U) => fun i j => overlap (F q.1.2) (F q.2.2) i j := by
      refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
      simp only [overlap, mul_apply, transpose_apply]
      exact Finset.measurable_fun_sum _ fun a _ => ((hF a i).comp measurable_fst.snd).mul ((hF a j).comp measurable_snd.snd)
    have co : Continuous fun A : r → r → ℝ => (Matrix.of A : Mat r) := continuous_id
    exact co.measurable.comp e
  have b : Measurable fun q : (c.J × U) × (c.J × U) => code s (c.dist q.1.1 q.2.1) := by
    have : Measurable fun q : c.J × c.J => code s (c.dist q.1 q.2) := measurable_of_countable _
    exact this.comp (measurable_fst.fst.prodMk measurable_snd.fst)
  exact a.prodMk b

theorem overlap_norm {A B : Matrix (Fin N) r ℝ} (hA : Aᵀ * A = 1) (hB : Bᵀ * B = 1) : ‖overlap A B‖ ≤ 1 := by
  have one : ‖(1 : Mat r)‖ ≤ 1 := by
    rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ => by simp
  have n {C : Matrix (Fin N) r ℝ} (hC : Cᵀ * C = 1) : ‖C‖ ≤ 1 := by
    have := Matrix.l2_opNorm_conjTranspose_mul_self C
    rw [conjTranspose_eq_transpose_of_trivial, hC] at this
    nlinarith [norm_nonneg C]
  have t : ‖Aᵀ‖ ≤ 1 := by
    have := Matrix.l2_opNorm_conjTranspose A
    rw [conjTranspose_eq_transpose_of_trivial] at this
    exact this.trans_le (n hA)
  exact (Matrix.l2_opNorm_mul _ _).trans (mul_le_one₀ t (norm_nonneg _) (n hB))

omit [DecidableEq r] in
/-- The table of overlaps of a list of frames. -/
theorem overlap_frame {A : ℕ → Matrix (Fin N) r ℝ} : Frame fun i j => overlap (A i) (A j) where
  flip i j := by simp [overlap, transpose_mul]
  pos n v := by
    simp_rw [quad_overlap]
    have : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ a, (A i *ᵥ v i) a * (A j *ᵥ v j) a = ∑ a, (∑ i ∈ Finset.range n, (A i *ᵥ v i) a) ^ 2 := by
      simp_rw [sq, Finset.sum_mul_sum]
      refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm) Finset.sum_comm
    rw [this]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The seeds are exchangeable. -/
theorem iid_perm (e : Equiv.Perm ℕ) : MeasurePreserving (fun (z : Seeds) i => z (e i)) iid iid := by
  have h := Measure.infinitePi_map_piCongrLeft (fun _ : ℕ => (volume : Measure unitInterval)) e.symm
  refine ⟨measurable_pi_lambda _ fun i => measurable_pi_apply _, ?_⟩
  refine Eq.trans ?_ h
  congr 1
  funext z i
  have := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => unitInterval) e.symm z (e i)
  rw [e.symm_apply_apply] at this
  exact this.symm

namespace Stir
variable (S : Stir ι k Y M U J) (c : Bush (gauss ι) k s) (ρ : Measure U) [IsProbabilityMeasure ρ] (ν : Measure Y) [IsProbabilityMeasure ν]

/-- The Gibbs measure at given amplitudes. -/
def gibbs (x : J → ℝ) (ω : ((Fin M → Y) × (ι → ℝ)) × c.A) : Measure (c.J × U) := (c.base ρ).tilted (c.energy (S.H x) ω)

theorem base_ne : NeZero (c.base ρ) := by
  obtain ⟨i⟩ : Nonempty c.J := inferInstance
  refine ⟨fun e => ?_⟩
  have q : (c.base ρ) ({i} ×ˢ univ) = 1 := by rw [Bush.base, Measure.prod_prod, Measure.count_singleton, measure_univ, one_mul]
  rw [e] at q
  simp at q

omit [DecidableEq J] in
/-- Independent draws exist. -/
theorem drawer [StandardBorelSpace U] (x : J → ℝ) : Nonempty (Drawer ((site M ι ν).prod c.μ) (S.gibbs c ρ x)) := by
  have := base_ne c ρ
  have : Nonempty U := ρ.nonempty_of_neZero
  obtain ⟨y, -, hy⟩ := c.sway (ρ := ρ) (mass1_light (ι := ι) (S.K0 x)) (S.load x) (site M ι ν)
  exact exists_drawer (c.energy_meas (S.load x)) (hy.mono fun ω h => h.int)

variable [StandardBorelSpace U] [MeasurableSpace (Mat r)]

/-- The law of the overlap array. -/
def arr (F : U → Matrix (Fin N) r ℝ) (x : J → ℝ) : Measure (Sheet (Block r)) :=
  (((site M ι ν).prod c.μ).prod iid).map ((Classical.choice (S.drawer c ρ ν x)).sheet (cell c F))

variable [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

omit [DecidableEq J] in
/-- **The array has the exact properties.** -/
theorem arr_shape (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) {F : U → Matrix (Fin N) r ℝ} (hF : ∀ a i, Measurable fun u => F u a i)
    (hU : ∀ u, (F u)ᵀ * F u = 1) (x : J → ℝ) : IsProbabilityMeasure (S.arr c ρ ν F x) ∧ Shape (S.arr c ρ ν F x) := by
  set d := Classical.choice (S.drawer c ρ ν x) with hd
  have mc := cell_meas c hF
  have sm := d.sheet_meas mc
  refine ⟨Measure.isProbabilityMeasure_map sm.aemeasurable, ?_⟩
  have all {p : Sheet (Block r) → Prop} (hp : MeasurableSet {R | p R}) (h : ∀ w, p (d.sheet (cell c F) w)) : ∀ᵐ R ∂S.arr c ρ ν F x, p R :=
    (ae_map_iff sm.aemeasurable hp).mpr (Eventually.of_forall h)
  have ex (w) : d.sheet (cell c F) w ∈ Bulk.exact (ι := r) := by
    set z : ℕ → c.J × U := fun i => d.F (w.1, w.2 i)
    have e1 : (fun i j => (d.sheet (cell c F) w i j).1) = fun i j => overlap (F (z i).2) (F (z j).2) := by
      funext i j
      by_cases h : i = j
      · subst h; simp [Drawer.sheet, overlap, hU]
      · simp [Drawer.sheet, h, cell, z]
    have e2 : (fun i j => (d.sheet (cell c F) w i j).2) = fun i j => if i = j then 1 else code s (c.dist (z i).1 (z j).1) := by
      funext i j
      by_cases h : i = j
      · subst h; simp [Drawer.sheet]
      · simp [Drawer.sheet, h, cell, z]
    refine ⟨⟨⟨fun i => by simp [Drawer.sheet], ?_⟩, ?_, ?_⟩, fun i j => ⟨?_, ?_⟩⟩
    · change Frame fun i j => (d.sheet (cell c F) w i j).1
      rw [e1]; exact overlap_frame
    · intro i j
      have a := congrFun (congrFun e2 i) j
      have b := congrFun (congrFun e2 j) i
      rw [a, b]
      have := sched_symm c.shape (z i).1 (z j).1
      simp only at this
      by_cases h : i = j
      · subst h; rfl
      · rw [if_neg h, if_neg (Ne.symm h), this]
    · rw [e2]; exact c.label_pos h0 h1 hm fun i => (z i).1
    · have a := congrFun (congrFun e1 i) j
      rw [a]; exact overlap_norm (hU _) (hU _)
    · have b := congrFun (congrFun e2 i) j
      rw [b]
      split_ifs
      · simp
      · have ht := Color.Schedule.height c.shape (z i).1 (z j).1
        simp only at ht
        have cm := code_mono h0 hm
        have l0 : 0 ≤ code s (c.dist (z i).1 (z j).1) := cm (by simp) ht (Nat.zero_le _)
        have l1 : code s (c.dist (z i).1 (z j).1) ≤ 1 := by
          rcases hq : c.dist (z i).1 (z j).1 with _ | q
          · simp [code]
          · have : q < k := by omega
            simp only [code, extend, dif_pos this]; exact (h1 _).le
        rw [abs_of_nonneg l0]; exact l1
  have ae : ∀ᵐ R ∂S.arr c ρ ν F x, R ∈ Bulk.exact (ι := r) := all exact_closed.measurableSet ex
  refine ⟨fun e => ?_, ae.mono fun _ h => h.1.1.1, ae.mono fun _ h => h.1.1.2, ae.mono fun _ h => h.1.2, ae.mono fun _ h => h.2⟩
  have pm : Measurable fun (R : Sheet (Block r)) i j => R (e i) (e j) :=
    measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => (measurable_pi_apply (e j)).comp (measurable_pi_apply (e i))
  refine ⟨pm, ?_⟩
  have pp : MeasurePreserving (Prod.map id fun (z : Seeds) i => z (e i)) (((site M ι ν).prod c.μ).prod iid) (((site M ι ν).prod c.μ).prod iid) :=
    (MeasurePreserving.id _).prod (iid_perm e)
  change ((((site M ι ν).prod c.μ).prod iid).map (d.sheet (cell c F))).map _ = (((site M ι ν).prod c.μ).prod iid).map (d.sheet (cell c F))
  rw [Measure.map_map pm sm]
  conv_rhs => rw [← pp.map_eq]
  rw [Measure.map_map sm pp.measurable]
  congr 1
  funext w i j
  simp [Drawer.sheet]
end Stir
end Projection.Gibbs
#print axioms Projection.Gibbs.Stir.arr_shape
