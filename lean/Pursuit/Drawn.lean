import Pursuit.BulkLimit
import Pursuit.SignSeeds
import Pursuit.Probe
import Mathlib.Probability.Kernel.Representation
/-! **The overlap array of a random Gibbs measure.** Independent draws are made from uniform seeds.
The insertion defect of the array law is the error of the identity for replicas. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval BoundedContinuousFunction
noncomputable section
namespace Projection.Gibbs
open Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign Projection.Replica
variable {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω} [IsProbabilityMeasure P]

/-- A measurable way to draw from a random law. -/
structure Drawer (P : Measure Ω) (K : Ω → Measure S) where
  F : Ω × I → S
  meas : Measurable F
  law : ∀ᵐ ω ∂P, (volume : Measure I).map (fun x => F (ω, x)) = K ω

/-- Composition with two measurable maps. -/
theorem comp2 {A B C D : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace C] [MeasurableSpace D] {h : A → B → C}
    (hh : Measurable (Function.uncurry h)) {a : D → A} {b : D → B} (ha : Measurable a) (hb : Measurable b) : Measurable fun x => h (a x) (b x) :=
  hh.comp (ha.prodMk hb)

omit [IsProbabilityMeasure P] in
theorem exists_drawer [StandardBorelSpace S] [Nonempty S] {G : Measure S} [SigmaFinite G] [NeZero G] {E : Ω → S → ℝ} (hE : Measurable (Function.uncurry E))
    (hf : ∀ᵐ ω ∂P, Integrable (fun y => Real.exp (E ω y)) G) : Nonempty (Drawer P fun ω => G.tilted (E ω)) := by
  classical
  have zm : Measurable fun ω => ∫ y, Real.exp (E ω y) ∂G := (hE.exp.stronglyMeasurable.integral_prod_right (ν := G)).measurable
  have dm : Measurable (Function.uncurry fun ω y => ENNReal.ofReal (Real.exp (E ω y) / ∫ y', Real.exp (E ω y') ∂G)) :=
    (hE.exp.div (zm.comp measurable_fst)).ennreal_ofReal
  let K₀ : Kernel Ω S := (Kernel.const Ω G).withDensity fun ω y => ENNReal.ofReal (Real.exp (E ω y) / ∫ y', Real.exp (E ω y') ∂G)
  have e0 (ω : Ω) : K₀ ω = G.tilted (E ω) := by
    change (Kernel.const Ω G).withDensity _ ω = _
    rw [Kernel.withDensity_apply _ dm, Kernel.const_apply]; rfl
  let A : Set Ω := {ω | K₀ ω univ = 1}
  have mA : MeasurableSet A := (K₀.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  let K₁ : Kernel Ω S := Kernel.piecewise mA K₀ (Kernel.const Ω (Measure.dirac (Classical.arbitrary S)))
  have mk : IsMarkovKernel K₁ := ⟨fun ω => by
    by_cases h : ω ∈ A
    · rw [Kernel.piecewise_apply, if_pos h]; exact ⟨h⟩
    · rw [Kernel.piecewise_apply, if_neg h, Kernel.const_apply]; infer_instance⟩
  obtain ⟨F, hF, hK⟩ := K₁.exists_measurable_map_eq_unitInterval
  refine ⟨⟨Function.uncurry F, hF, hf.mono fun ω hω => ?_⟩⟩
  have p : IsProbabilityMeasure (G.tilted (E ω)) := isProbabilityMeasure_tilted hω
  have h : ω ∈ A := by change K₀ ω univ = 1; rw [e0]; exact measure_univ
  have := hK ω
  rw [Kernel.piecewise_apply, if_pos h, e0] at this
  exact this

/-- The average over the randomness and `n` draws. -/
def draws (P : Measure Ω) (K : Ω → Measure S) (n : ℕ) (Φ : Ω → (Fin n → S) → ℝ) : ℝ := ∫ ω, ∫ s, Φ ω s ∂(Measure.pi fun _ : Fin n => K ω) ∂P

namespace Drawer
variable {K : Ω → Measure S} (d : Drawer P K)

include d in
omit [IsProbabilityMeasure P] in
theorem prob : ∀ᵐ ω ∂P, IsProbabilityMeasure (K ω) := d.law.mono fun ω h => by
  rw [← h]; exact Measure.isProbabilityMeasure_map (d.meas.comp measurable_prodMk_left).aemeasurable

/-- The first `n` draws. -/
def pick (n : ℕ) (w : Ω × Seeds) (i : Fin n) : S := d.F (w.1, w.2 i)

omit [IsProbabilityMeasure P] in
theorem pick_meas (n : ℕ) : Measurable (d.pick n) :=
  measurable_pi_lambda _ fun i => d.meas.comp (measurable_fst.prodMk ((measurable_pi_apply (i:ℕ)).comp measurable_snd))

/-- **The draws have the right law.** -/
theorem pick_integral {n : ℕ} {Φ : Ω → (Fin n → S) → ℝ} (m : Measurable (Function.uncurry Φ)) {B : ℝ} (hB : ∀ᵐ w ∂P.prod iid, |Φ w.1 (d.pick n w)| ≤ B) :
    ∫ w, Φ w.1 (d.pick n w) ∂P.prod iid = draws P K n Φ := by
  have mm : Measurable fun w : Ω × Seeds => Φ w.1 (d.pick n w) := m.comp (measurable_fst.prodMk (d.pick_meas n))
  have i : Integrable (fun w : Ω × Seeds => Φ w.1 (d.pick n w)) (P.prod iid) := Integrable.of_bound mm.aestronglyMeasurable B hB
  rw [integral_prod _ i, draws]
  refine integral_congr_ae (d.law.mono fun ω h => ?_)
  have fm : Measurable fun x : I => d.F (ω, x) := d.meas.comp measurable_prodMk_left
  have q := Measure.pi_map_pi (μ := fun _ : Fin n => (volume : Measure I)) (f := fun _ x => d.F (ω, x)) fun _ => fm.aemeasurable
  have t : MeasurePreserving (fun z : Seeds => d.pick n (ω, z)) iid (Measure.pi fun _ : Fin n => K ω) := by
    refine ⟨(d.pick_meas n).comp measurable_prodMk_left, ?_⟩
    have fp : Measurable fun (x : Fin n → I) (i : Fin n) => d.F (ω, x i) := measurable_pi_lambda _ fun i => fm.comp (measurable_pi_apply i)
    have r := Measure.map_map (μ := iid) fp (take_law n).measurable
    rw [(take_law n).map_eq] at r
    refine r.symm.trans (q.trans ?_)
    simp only [h]
  have mω : Measurable (Φ ω) := m.comp measurable_prodMk_left
  have r := integral_map (μ := iid) t.measurable.aemeasurable mω.aestronglyMeasurable
  rw [t.map_eq] at r
  exact r.symm
end Drawer

/-- One more draw. -/
theorem last_draw (μ : Measure S) [IsProbabilityMeasure μ] {n : ℕ} {g : (Fin n → S) → ℝ} (gm : Measurable g) {h : S → S → ℝ} (hm : Measurable (Function.uncurry h)) (i : Fin n)
    {B C : ℝ} (hg : ∀ s, |g s| ≤ B) (hh : ∀ a b, |h a b| ≤ C) :
    ∫ s : Fin (n + 1) → S, g (fun j => s j.castSucc) * h (s i.castSucc) (s (Fin.last n)) ∂(Measure.pi fun _ => μ) =
      ∫ s : Fin n → S, g s * ∫ b, h (s i) b ∂μ ∂(Measure.pi fun _ => μ) := by
  have e := (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) (Fin.last n))
  have m : Measurable fun z : S × (Fin n → S) => g z.2 * h (z.2 i) z.1 :=
    (gm.comp measurable_snd).mul (comp2 hm ((measurable_pi_apply i).comp measurable_snd) measurable_fst)
  have ii : Integrable (fun z : S × (Fin n → S) => g z.2 * h (z.2 i) z.1) (μ.prod (Measure.pi fun _ => μ)) :=
    Integrable.of_bound m.aestronglyMeasurable (B * C) (Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hg _) (hh _ _) (abs_nonneg _) ((abs_nonneg _).trans (hg z.2)))
  have a : ∫ s : Fin (n + 1) → S, g (fun j => s j.castSucc) * h (s i.castSucc) (s (Fin.last n)) ∂(Measure.pi fun _ => μ) =
      ∫ z, g z.2 * h (z.2 i) z.1 ∂μ.prod (Measure.pi fun _ => μ) := by
    rw [← e.map_eq, integral_map e.measurable.aemeasurable m.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun s => ?_)
    simp [MeasurableEquiv.piFinSuccAbove_apply]
    rfl
  rw [a, integral_prod_symm _ ii]
  refine integral_congr_ae (Eventually.of_forall fun s => ?_)
  simp only
  rw [integral_const_mul]

variable {ι : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Projection.Ordered.Mat ι)]

/-- The array of blocks of the draws, with the top block on the diagonal. -/
def Drawer.sheet {K : Ω → Measure S} (d : Drawer P K) (blk : S → S → Block ι) (w : Ω × Seeds) : Sheet (Block ι) :=
  fun i j => if i = j then (1, 1) else blk (d.F (w.1, w.2 i)) (d.F (w.1, w.2 j))

/-- The blocks of finitely many states. -/
def tableau (blk : S → S → Block ι) (n : ℕ) (s : Fin n → S) : Fin n × Fin n → Block ι := fun z => if z.1 = z.2 then (1, 1) else blk (s z.1) (s z.2)

variable {K : Ω → Measure S} (d : Drawer P K) {blk : S → S → Block ι} (mb : Measurable (Function.uncurry blk))
include mb

omit [Fintype ι] [IsProbabilityMeasure P] in
theorem Drawer.sheet_meas : Measurable (d.sheet blk) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  by_cases h : i = j
  · simp only [Drawer.sheet, if_pos h]; exact measurable_const
  · simp only [Drawer.sheet, if_neg h]
    have a (l : ℕ) : Measurable fun w : Ω × Seeds => d.F (w.1, w.2 l) := d.meas.comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))
    exact comp2 mb (a i) (a j)

omit [Fintype ι] in
theorem tableau_meas (n : ℕ) : Measurable (tableau blk n) := by
  refine measurable_pi_lambda _ fun z => ?_
  by_cases h : z.1 = z.2
  · simp only [tableau, if_pos h]; exact measurable_const
  · simp only [tableau, if_neg h]; exact comp2 mb (measurable_pi_apply z.1) (measurable_pi_apply z.2)

variable [BorelSpace (Projection.Ordered.Mat ι)] [SecondCountableTopology (Projection.Ordered.Mat ι)]

omit [Fintype ι] in
/-- **The defect of the array law**, in terms of draws. -/
theorem Drawer.defect_eq {φ : Block ι → ℝ} (hφ : Measurable φ) {C : ℝ} (hC : ∀ a b, |φ (blk a b)| ≤ C) {n : ℕ} (i : Fin n) (f : (Fin n × Fin n → Block ι) →ᵇ ℝ) :
    defect ((P.prod iid).map (d.sheet blk)) φ i f =
      n * draws P K n (fun ω s => f (tableau blk n s) * ∫ b, φ (blk (s i) b) ∂K ω) -
        (draws P K n (fun _ s => f (tableau blk n s)) * draws P K 1 (fun ω s => ∫ b, φ (blk (s 0) b) ∂K ω) +
          ∑ j : Fin n, if i = j then 0 else draws P K n (fun _ s => f (tableau blk n s) * φ (blk (s i) (s j)))) := by
  have sm := d.sheet_meas mb
  have fb (z) : |f z| ≤ ‖f‖ := f.norm_coe_le_norm z
  have tm := tableau_meas mb (blk := blk) n
  have ft : Measurable fun s : Fin n → S => f (tableau blk n s) := f.continuous.measurable.comp tm
  have km : Measurable (Function.uncurry fun a b => φ (blk a b)) := hφ.comp mb
  have C0 (a : S) : 0 ≤ C := (abs_nonneg _).trans (hC a a)
  have at2 (a b : ℕ) : Measurable fun R : Sheet (Block ι) => R a b := (measurable_pi_apply b).comp (measurable_pi_apply a)
  have panm : Measurable (pan (X := Block ι) n) := measurable_pi_lambda _ fun z => at2 _ _
  have pansheet (w : Ω × Seeds) : pan n (d.sheet blk w) = tableau blk n (d.pick n w) := by
    funext z; simp only [pan, Drawer.sheet, tableau, Fin.val_inj]; rfl
  have fp : Measurable fun R : Sheet (Block ι) => f (pan n R) := f.continuous.measurable.comp panm
  have pq (a b : ℕ) : Measurable fun R : Sheet (Block ι) => φ (R a b) := hφ.comp (at2 a b)
  have fq (a b : ℕ) : Measurable fun R : Sheet (Block ι) => f (pan n R) * φ (R a b) := fp.mul (pq a b)
  -- the first term
  have t1 : ∫ R, f (pan n R) * φ (R i n) ∂(P.prod iid).map (d.sheet blk) = draws P K n (fun ω s => f (tableau blk n s) * ∫ b, φ (blk (s i) b) ∂K ω) := by
    rw [integral_map sm.aemeasurable (fq _ _).aestronglyMeasurable]
    have m : Measurable (Function.uncurry fun (_ : Ω) (s : Fin (n + 1) → S) => f (tableau blk n fun j => s j.castSucc) * φ (blk (s i.castSucc) (s (Fin.last n)))) := by
      refine Measurable.mul (ft.comp (measurable_pi_lambda _ fun j => (measurable_pi_apply _).comp measurable_snd)) ?_
      exact comp2 km ((measurable_pi_apply i.castSucc).comp measurable_snd) ((measurable_pi_apply (Fin.last n)).comp measurable_snd)
    have q := d.pick_integral m (B := ‖f‖ * C) (Eventually.of_forall fun w => by
      rw [abs_mul]; exact mul_le_mul (fb _) (hC _ _) (abs_nonneg _) (norm_nonneg _))
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)) (q.trans ?_)
    · simp only [pansheet]
      congr 2
      simp only [Drawer.sheet]
      rw [if_neg (Nat.ne_of_lt i.2)]
      rfl
    · refine integral_congr_ae (d.prob.mono fun ω h => ?_)
      exact last_draw (K ω) ft km i (fun s => fb _) hC
  have t2 : ∫ R, f (pan n R) ∂(P.prod iid).map (d.sheet blk) = draws P K n (fun _ s => f (tableau blk n s)) := by
    rw [integral_map sm.aemeasurable fp.aestronglyMeasurable]
    simp only [pansheet]
    exact d.pick_integral (Φ := fun _ s => f (tableau blk n s)) (ft.comp measurable_snd) (B := ‖f‖) (Eventually.of_forall fun w => fb _)
  have t3 : ∫ R, φ (R 0 1) ∂(P.prod iid).map (d.sheet blk) = draws P K 1 (fun ω s => ∫ b, φ (blk (s 0) b) ∂K ω) := by
    rw [integral_map sm.aemeasurable (pq _ _).aestronglyMeasurable]
    have m : Measurable (Function.uncurry fun (_ : Ω) (s : Fin (1 + 1) → S) => φ (blk (s (Fin.castSucc 0)) (s (Fin.last 1)))) :=
      comp2 km ((measurable_pi_apply (Fin.castSucc 0)).comp measurable_snd) ((measurable_pi_apply (Fin.last 1)).comp measurable_snd)
    have q := d.pick_integral m (B := C) (Eventually.of_forall fun w => hC _ _)
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)) (q.trans ?_)
    · simp only [Drawer.sheet]
      rw [if_neg (by decide)]
      rfl
    · refine integral_congr_ae (d.prob.mono fun ω h => ?_)
      have := last_draw (K ω) (g := fun _ => 1) measurable_const km (0 : Fin 1) (B := 1) (fun _ => by simp) hC
      simpa only [one_mul] using this
  have t4 (j : Fin n) (hj : i ≠ j) : ∫ R, f (pan n R) * φ (R i j) ∂(P.prod iid).map (d.sheet blk) = draws P K n (fun _ s => f (tableau blk n s) * φ (blk (s i) (s j))) := by
    rw [integral_map sm.aemeasurable (fq _ _).aestronglyMeasurable]
    have m : Measurable (Function.uncurry fun (_ : Ω) (s : Fin n → S) => f (tableau blk n s) * φ (blk (s i) (s j))) :=
      Measurable.mul (ft.comp measurable_snd) (comp2 km ((measurable_pi_apply i).comp measurable_snd) ((measurable_pi_apply j).comp measurable_snd))
    have q := d.pick_integral m (B := ‖f‖ * C) (Eventually.of_forall fun w => by
      rw [abs_mul]; exact mul_le_mul (fb _) (hC _ _) (abs_nonneg _) (norm_nonneg _))
    refine Eq.trans (integral_congr_ae (Eventually.of_forall fun w => ?_)) q
    simp only [pansheet]
    congr 2
    simp only [Drawer.sheet]
    rw [if_neg (Fin.val_ne_of_ne hj)]
    rfl
  rw [defect, t1, t2, t3]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : i = j
  · rw [if_pos hj, if_pos hj]
  · rw [if_neg hj, if_neg hj, t4 j hj]
end Projection.Gibbs
#print axioms Projection.Gibbs.exists_drawer
#print axioms Projection.Gibbs.Drawer.defect_eq
