import Pursuit.RungPush
import Pursuit.Helly
/-! **The mean product at two leaves increases with their common depth.** The mean of a product of the
same function at two leaves is the second moment of a conditional mean, which grows with the depth. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade

variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P] {κ : Measure X} [IsProbabilityMeasure κ] {b : X → ℝ}

/-- One step of the integral along one branch. -/
theorem lane_int (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) (p : P)
    {φ : (Fin (k + 1) → X) → ℝ} (mφ : Measurable φ) {K : ℝ} (hK : ∀ z, |φ z| ≤ K) :
    ∫ z, φ z ∂lane κ (k + 1) s f p = ∫ x, ∫ z, φ (Fin.cons x z) ∂lane κ k (Fin.tail s) (shift f) (p, x) ∂turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p := by
  have T := hf.turn hb hs
  have L := hf.shift.lane hb (s := Fin.tail s) fun i => hs _
  have L' : IsMarkovKernel (atParent (lane κ k (Fin.tail s) (shift f)) p) := ⟨fun x => L.isProbabilityMeasure (p, x)⟩
  rw [lane_succ hb hs hf, integral_map cons_meas.aemeasurable mφ.aestronglyMeasurable, Measure.integral_compProd]
  · rfl
  · exact Integrable.of_bound (mφ.comp cons_meas).aestronglyMeasurable K (Eventually.of_forall fun z => hK _)

/-- One step of the integral along two branches. -/
theorem lanes_int (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) (n : ℕ) (p : P)
    {φ : (Fin (k + 1) → X) × (Fin (k + 1) → X) → ℝ} (mφ : Measurable φ) {K : ℝ} (hK : ∀ z, |φ z| ≤ K) :
    ∫ z, φ z ∂lanes κ (k + 1) s f (n + 1) p =
      ∫ x, ∫ z, φ (Fin.cons x z.1, Fin.cons x z.2) ∂lanes κ k (Fin.tail s) (shift f) n (p, x) ∂turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p := by
  have T := hf.turn hb hs
  have L := hf.shift.lanes hb (s := Fin.tail s) (fun i => hs _) n
  have L' : IsMarkovKernel (atParent (lanes κ k (Fin.tail s) (shift f) n) p) := ⟨fun x => L.isProbabilityMeasure (p, x)⟩
  rw [lanes_succ hb hs hf, integral_map cons_two.aemeasurable mφ.aestronglyMeasurable, Measure.integral_compProd]
  · rfl
  · exact Integrable.of_bound (mφ.comp cons_two).aestronglyMeasurable K (Eventually.of_forall fun z => hK _)

/-- Two branches that separate at the root are independent. -/
theorem lanes_root (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) (p : P) (φ ψ : (Fin k → X) → ℝ) :
    ∫ z, φ z.1 * ψ z.2 ∂lanes κ k s f 0 p = (∫ z, φ z ∂lane κ k s f p) * ∫ z, ψ z ∂lane κ k s f p := by
  cases k with
  | zero =>
    rw [lanes, lane, Kernel.const_apply, Kernel.const_apply]
    have e (g : (Fin 0 → X) → ℝ) : ∫ z, g z ∂(Measure.dirac Fin.elim0 : Measure (Fin 0 → X)) = g Fin.elim0 := by
      rw [show g = fun _ => g Fin.elim0 from funext fun z => congrArg g (Subsingleton.elim _ _)]; simp
    have e' (g : (Fin 0 → X) × (Fin 0 → X) → ℝ) : ∫ z, g z ∂(Measure.dirac (Fin.elim0, Fin.elim0) : Measure ((Fin 0 → X) × (Fin 0 → X))) = g (Fin.elim0, Fin.elim0) := by
      rw [show g = fun _ => g (Fin.elim0, Fin.elim0) from funext fun z => congrArg g (Subsingleton.elim _ _)]; simp
    rw [e, e, e']
  | succ k =>
    have := hf.lane hb hs
    rw [lanes_zero hb hs hf]
    exact integral_prod_mul φ ψ

/-- **Properties of the mean product.** -/
theorem lanes_product (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) (n : ℕ) (p : P)
    {φ ψ : (Fin k → X) → ℝ} (mφ : Measurable φ) (mψ : Measurable ψ) {K : ℝ} (hK : ∀ z, |φ z| ≤ K) (hK' : ∀ z, |ψ z| ≤ K) :
    ∫ z, φ z.1 * ψ z.2 ∂lanes κ k s f n p = ∫ z, ψ z.1 * φ z.2 ∂lanes κ k s f n p ∧ 0 ≤ ∫ z, φ z.1 * φ z.2 ∂lanes κ k s f n p ∧
      ∫ z, φ z.1 * φ z.2 ∂lanes κ k s f n p ≤ ∫ z, φ z.1 * φ z.2 ∂lanes κ k s f (n + 1) p := by
  have K0 : 0 ≤ K := by
    obtain ⟨x⟩ := κ.nonempty_of_neZero
    exact (abs_nonneg _).trans (hK fun _ => x)
  induction k generalizing P n with
  | zero =>
    have e (m : ℕ) : lanes κ 0 s f m = lanes κ 0 s f 0 := rfl
    rw [e n, e (n + 1), lanes_root hb hs hf, lanes_root hb hs hf, lanes_root hb hs hf]
    exact ⟨mul_comm _ _, mul_self_nonneg _, le_rfl⟩
  | succ k ih =>
    have T := hf.turn hb hs
    have ht (i : Fin k) : 0 < Fin.tail s i := hs _
    have mc (x : X) : Measurable fun z : Fin k → X => (Fin.cons x z : Fin (k + 1) → X) := cons_meas.comp measurable_prodMk_left
    have pb {φ ψ : (Fin (k + 1) → X) → ℝ} (h : ∀ z, |φ z| ≤ K) (h' : ∀ z, |ψ z| ≤ K) (z : (Fin (k + 1) → X) × (Fin (k + 1) → X)) : |φ z.1 * ψ z.2| ≤ K * K := by
      rw [abs_mul]; exact mul_le_mul (h _) (h' _) (abs_nonneg _) K0
    have pm {φ ψ : (Fin (k + 1) → X) → ℝ} (m : Measurable φ) (m' : Measurable ψ) : Measurable fun z : (Fin (k + 1) → X) × (Fin (k + 1) → X) => φ z.1 * ψ z.2 := (m.comp measurable_fst).mul (m'.comp measurable_snd)
    -- bounded functions of the first mark
    have im (m : ℕ) : Integrable (fun x => ∫ z, φ (Fin.cons x z.1) * φ (Fin.cons x z.2) ∂lanes κ k (Fin.tail s) (shift f) m (p, x)) (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p) := by
      have L := hf.shift.lanes hb ht m
      have L' : IsMarkovKernel (atParent (lanes κ k (Fin.tail s) (shift f) m) p) := ⟨fun x => L.isProbabilityMeasure (p, x)⟩
      have sm : StronglyMeasurable fun z : X × ((Fin k → X) × (Fin k → X)) => φ (Fin.cons z.1 z.2.1) * φ (Fin.cons z.1 z.2.2) := ((pm mφ mφ).comp cons_two).stronglyMeasurable
      have q := sm.integral_kernel_prod_right' (κ := atParent (lanes κ k (Fin.tail s) (shift f) m) p)
      refine Integrable.of_bound q.aestronglyMeasurable (K * K) (Eventually.of_forall fun x => ?_)
      have := norm_integral_le_of_norm_le_const (μ := atParent (lanes κ k (Fin.tail s) (shift f) m) p x) (f := fun z => φ (Fin.cons x z.1) * φ (Fin.cons x z.2)) (C := K * K)
        (Eventually.of_forall fun z => pb hK hK (Fin.cons x z.1, Fin.cons x z.2))
      rwa [probReal_univ, mul_one] at this
    cases n with
    | zero =>
      rw [lanes_root hb hs hf, lanes_root hb hs hf, lanes_root hb hs hf, lanes_int hb hs hf 0 p (pm mφ mφ) (pb hK hK), lane_int hb hs hf p mφ hK]
      refine ⟨mul_comm _ _, mul_self_nonneg _, ?_⟩
      have L := hf.shift.lane hb ht
      have L' : IsMarkovKernel (atParent (lane κ k (Fin.tail s) (shift f)) p) := ⟨fun x => L.isProbabilityMeasure (p, x)⟩
      set m : X → ℝ := fun x => ∫ z, φ (Fin.cons x z) ∂lane κ k (Fin.tail s) (shift f) (p, x) with hm
      have e (x : X) : ∫ z, φ (Fin.cons x z.1) * φ (Fin.cons x z.2) ∂lanes κ k (Fin.tail s) (shift f) 0 (p, x) = m x * m x := lanes_root hb ht hf.shift (p, x) (fun z => φ (Fin.cons x z)) fun z => φ (Fin.cons x z)
      simp only [e]
      have sm : StronglyMeasurable fun z : X × (Fin k → X) => φ (Fin.cons z.1 z.2) := (mφ.comp cons_meas).stronglyMeasurable
      have q : StronglyMeasurable m := sm.integral_kernel_prod_right' (κ := atParent (lane κ k (Fin.tail s) (shift f)) p)
      have mb (x) : |m x| ≤ K := by
        have := norm_integral_le_of_norm_le_const (μ := atParent (lane κ k (Fin.tail s) (shift f)) p x) (f := fun z => φ (Fin.cons x z)) (C := K) (Eventually.of_forall fun z => hK _)
        rwa [probReal_univ, mul_one] at this
      have ml : MemLp m 2 (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p) := MemLp.of_bound q.aestronglyMeasurable K (Eventually.of_forall mb)
      have v := variance_nonneg m (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p)
      rw [variance_eq_sub ml] at v
      have s1 : ∫ x, (m ^ 2) x ∂(turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p) = ∫ x, m x * m x ∂(turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p) :=
        integral_congr_ae (Eventually.of_forall fun x => by simp only [Pi.pow_apply, sq])
      rw [s1, sq] at v
      linarith
    | succ n =>
      have h (x : X) (n : ℕ) := ih ht hf.shift n (p, x) (φ := fun z => φ (Fin.cons x z)) (ψ := fun z => ψ (Fin.cons x z)) (mφ.comp (mc x)) (mψ.comp (mc x)) (fun z => hK _) (fun z => hK' _)
      rw [lanes_int hb hs hf n p (pm mφ mψ) (pb hK hK'), lanes_int hb hs hf n p (pm mψ mφ) (pb hK' hK), lanes_int hb hs hf n p (pm mφ mφ) (pb hK hK), lanes_int hb hs hf (n + 1) p (pm mφ mφ) (pb hK hK)]
      exact ⟨integral_congr_ae (Eventually.of_forall fun x => (h x n).1), integral_nonneg fun x => (h x n).2.1, integral_mono (im n) (im (n + 1)) fun x => (h x n).2.2⟩

section mean
open Matrix Projection.Ordered
open scoped MatrixOrder
variable {Y : Type} [MeasurableSpace Y] {α β : Type} [Fintype α] [Fintype β] {k : ℕ}

/-- The matrix of the mean products of the first derivatives. -/
def hatOf (ν : Measure Y) (s : Fin k → ℝ) (h : Pot Y α) (C : α → Coef β k) (d : ℕ) : Mat α := of fun i j => meanOf ν s h C (fun y x x' => h.f1 i y x * h.f1 j y x') d

variable (ν : Measure Y) [IsProbabilityMeasure ν] {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (h : Pot Y α) (C : α → Coef β k)

set_option maxHeartbeats 1000000 in
include hs in
theorem hatOf_props (d : ℕ) : (hatOf ν s h C d)ᵀ = hatOf ν s h C d ∧ ∀ v, 0 ≤ quad v (hatOf ν s h C d) ∧ quad v (hatOf ν s h C d) ≤ quad v (hatOf ν s h C (d + 1)) := by
  have hb := mass1_light (ι := β) (le_refl (0:ℝ))
  have t := slab_tame h C
  have L (n : ℕ) := t.lanes hb hs n
  have md : Measurable fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => (drive C q.1.2 q.2.1, drive C q.1.2 q.2.2) :=
    ((drive_meas (Q := Y) C).comp (measurable_fst.prodMk measurable_snd.fst : Measurable fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => (q.1, q.2.1))).prodMk
      ((drive_meas (Q := Y) C).comp (measurable_fst.prodMk measurable_snd.snd : Measurable fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => (q.1, q.2.2)))
  have m1 (i : α) : Measurable fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => h.f1 i q.1.1 (drive C q.1.2 q.2.1) := (h.f1_meas i).comp (measurable_fst.fst.prodMk md.fst)
  have m2 (i : α) : Measurable fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => h.f1 i q.1.1 (drive C q.1.2 q.2.2) := (h.f1_meas i).comp (measurable_fst.fst.prodMk md.snd)
  -- a linear combination of the derivatives
  let φ : (α → ℝ) → (Y × (β → ℝ)) → (Fin k → β → ℝ) → ℝ := fun v p z => ∑ i, v i * h.f1 i p.1 (drive C p.2 z)
  have mφ (v p) : Measurable (φ v p) := Finset.measurable_fun_sum _ fun i _ => ((h.f1_meas i).comp (measurable_const.prodMk ((drive_meas (Q := Unit) C).comp (measurable_const.prodMk measurable_id : Measurable fun z : Fin k → β → ℝ => (((), p.2), z))))).const_mul _
  have bφ (v p z) : |φ v p z| ≤ ∑ i, |v i| * h.L := (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h.f1_le _ _ _) (abs_nonneg _))
  have ib (n : ℕ) (i j : α) : Integrable (fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => h.f1 i q.1.1 (drive C q.1.2 q.2.1) * h.f1 j q.1.1 (drive C q.1.2 q.2.2)) ((ν.prod (gauss β)) ⊗ₘ lanes (gauss β) k s (slab h C) n) :=
    Integrable.of_bound ((m1 i).mul (m2 j)).aestronglyMeasurable (h.L * h.L) (Eventually.of_forall fun q => by
      rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (h.f1_le _ _ _) (h.f1_le _ _ _) (abs_nonneg _) h.L0)
  have qe (n : ℕ) (v : α → ℝ) : quad v (hatOf ν s h C n) = ∫ p, ∫ z, φ v p z.1 * φ v p z.2 ∂lanes (gauss β) k s (slab h C) n p ∂ν.prod (gauss β) := by
    have ii : Integrable (fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => φ v q.1 q.2.1 * φ v q.1 q.2.2) ((ν.prod (gauss β)) ⊗ₘ lanes (gauss β) k s (slab h C) n) := by
      refine Integrable.of_bound ((Finset.measurable_fun_sum _ fun i _ => (m1 i).const_mul _).mul (Finset.measurable_fun_sum _ fun i _ => (m2 i).const_mul _)).aestronglyMeasurable
        ((∑ i, |v i| * h.L) * ∑ i, |v i| * h.L) (Eventually.of_forall fun q => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (bφ _ _ _) (bφ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (bφ v q.1 q.2.1))
    rw [← Measure.integral_compProd ii]
    have e : (fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => φ v q.1 q.2.1 * φ v q.1 q.2.2) = fun q => ∑ i, ∑ j, v i * v j * (h.f1 i q.1.1 (drive C q.1.2 q.2.1) * h.f1 j q.1.1 (drive C q.1.2 q.2.2)) := by
      funext q
      simp only [φ, Finset.sum_mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [e, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (ib n i j).const_mul _]
    simp only [quad, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => (ib n i j).const_mul _]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [integral_const_mul, hatOf, of_apply, meanOf]; ring
  have im (n : ℕ) (v : α → ℝ) : Integrable (fun p => ∫ z, φ v p z.1 * φ v p z.2 ∂lanes (gauss β) k s (slab h C) n p) (ν.prod (gauss β)) := by
    have := L n
    have sm : StronglyMeasurable fun q : (Y × (β → ℝ)) × ((Fin k → β → ℝ) × (Fin k → β → ℝ)) => φ v q.1 q.2.1 * φ v q.1 q.2.2 :=
      ((Finset.measurable_fun_sum _ fun i _ => (m1 i).const_mul _).mul (Finset.measurable_fun_sum _ fun i _ => (m2 i).const_mul _)).stronglyMeasurable
    refine Integrable.of_bound (sm.integral_kernel_prod_right' (κ := lanes (gauss β) k s (slab h C) n)).aestronglyMeasurable ((∑ i, |v i| * h.L) * ∑ i, |v i| * h.L) (Eventually.of_forall fun p => ?_)
    have := norm_integral_le_of_norm_le_const (μ := lanes (gauss β) k s (slab h C) n p) (f := fun z => φ v p z.1 * φ v p z.2) (C := (∑ i, |v i| * h.L) * ∑ i, |v i| * h.L)
      (Eventually.of_forall fun z => by rw [Real.norm_eq_abs, abs_mul]; exact mul_le_mul (bφ _ _ _) (bφ _ _ _) (abs_nonneg _) ((abs_nonneg _).trans (bφ v p z.1)))
    rwa [probReal_univ, mul_one] at this
  refine ⟨?_, fun v => ?_⟩
  · ext i j
    simp only [transpose_apply, hatOf, of_apply, meanOf]
    have := L d
    rw [Measure.integral_compProd (ib d j i), Measure.integral_compProd (ib d i j)]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    have mf (i : α) : Measurable fun z : Fin k → β → ℝ => h.f1 i p.1 (drive C p.2 z) :=
      (h.f1_meas i).comp (measurable_const.prodMk ((drive_meas (Q := Unit) C).comp (measurable_const.prodMk measurable_id : Measurable fun z : Fin k → β → ℝ => (((), p.2), z))))
    exact (lanes_product hb hs t d p (mf j) (mf i) (fun _ => h.f1_le _ _ _) fun _ => h.f1_le _ _ _).1
  · rw [qe, qe]
    have g (p) := lanes_product hb hs t d p (mφ v p) (mφ v p) (bφ v p) (bφ v p)
    exact ⟨integral_nonneg fun p => (g p).2.1, integral_mono (im d v) (im (d + 1) v) fun p => (g p).2.2⟩

include hs in
/-- **The mean matrix is positive and increases with the depth.** -/
theorem hatOf_order [DecidableEq α] : (∀ d, 0 ≤ hatOf ν s h C d) ∧ Monotone (hatOf ν s h C) := by
  have P := hatOf_props ν hs h C
  refine ⟨fun d => nonneg_iff_posSemidef.mpr (PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ((P d).2 v).1), monotone_nat_of_le_succ fun d => Matrix.le_iff.mpr (PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v => ?_)⟩
  · exact (P d).1
  · change (hatOf ν s h C (d + 1) - hatOf ν s h C d)ᵀ = _
    rw [transpose_sub, (P d).1, (P (d + 1)).1]
  · have := ((P d).2 v).2
    have e : 0 ≤ quad v (hatOf ν s h C (d + 1) - hatOf ν s h C d) := by rw [quad_sub]; linarith
    exact e

include hs in
theorem hatOf_entry (d : ℕ) (i j : α) : |hatOf ν s h C d i j| ≤ h.L * h.L :=
  meanOf_le ν hs h C (g := fun y x x' => h.f1 i y x * h.f1 j y x') (fun y x x' => by
    rw [abs_mul]; exact mul_le_mul (h.f1_le _ _ _) (h.f1_le _ _ _) (abs_nonneg _) h.L0) d
end mean
end Projection.Gibbs
#print axioms Projection.Gibbs.lanes_product
#print axioms Projection.Gibbs.hatOf_order
