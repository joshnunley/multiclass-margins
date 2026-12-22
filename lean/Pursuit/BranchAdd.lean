import Pursuit.BranchComp
/-! **Independent marks.** For a sum of two energies of independent marks the values add, and the laws
of the marks along one and two branches are products. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X₁ X₂ P : Type} [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace P] {κ₁ : Measure X₁} {κ₂ : Measure X₂} [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
  {b₁ : X₁ → ℝ} {b₂ : X₂ → ℝ} {k : ℕ}

/-- The sum of two energies of independent marks. -/
def both (f₁ : P × (Fin k → X₁) → ℝ) (f₂ : P × (Fin k → X₂) → ℝ) (z : P × (Fin k → X₁ × X₂)) : ℝ := f₁ (z.1, fun i => (z.2 i).1) + f₂ (z.1, fun i => (z.2 i).2)

theorem Light.both (h₁ : Light κ₁ b₁) (h₂ : Light κ₂ b₂) : Light (κ₁.prod κ₂) fun x => b₁ x.1 + b₂ x.2 where
  meas := (h₁.meas.comp measurable_fst).add (h₂.meas.comp measurable_snd)
  nonneg x := add_nonneg (h₁.nonneg _) (h₂.nonneg _)
  fin r := by
    refine ((h₁.fin r).mul_prod (h₂.fin r)).congr (Eventually.of_forall fun x => ?_)
    simp only
    rw [← Real.exp_add, ← mul_add]

theorem Tame.both {a₁ a₂ : P → ℝ} {f₁ : P × (Fin k → X₁) → ℝ} {f₂ : P × (Fin k → X₂) → ℝ} (h₁ : Tame b₁ a₁ f₁) (h₂ : Tame b₂ a₂ f₂) :
    Tame (fun x : X₁ × X₂ => b₁ x.1 + b₂ x.2) (fun p => a₁ p + a₂ p) (Gibbs.both f₁ f₂) where
  meas := by
    have m1 : Measurable fun z : P × (Fin k → X₁ × X₂) => (z.1, fun i => (z.2 i).1) := measurable_fst.prodMk (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).fst)
    have m2 : Measurable fun z : P × (Fin k → X₁ × X₂) => (z.1, fun i => (z.2 i).2) := measurable_fst.prodMk (measurable_pi_lambda _ fun i => ((measurable_pi_apply i).comp measurable_snd).snd)
    exact (h₁.meas.comp m1).add (h₂.meas.comp m2)
  grow p x := by
    refine (abs_add_le _ _).trans ((add_le_add (h₁.grow p _) (h₂.grow p _)).trans (le_of_eq ?_))
    simp only
    rw [Finset.sum_add_distrib]; ring

theorem shift_both (f₁ : P × (Fin (k + 1) → X₁) → ℝ) (f₂ : P × (Fin (k + 1) → X₂) → ℝ) : shift (both f₁ f₂) =
    both (P := P × (X₁ × X₂)) (fun z => shift f₁ ((z.1.1, z.1.2.1), z.2)) fun z => shift f₂ ((z.1.1, z.1.2.2), z.2) := by
  funext z
  have e1 : (fun i => ((Fin.cons z.1.2 z.2 : Fin (k + 1) → X₁ × X₂) i).1) = Fin.cons z.1.2.1 fun i => (z.2 i).1 := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  have e2 : (fun i => ((Fin.cons z.1.2 z.2 : Fin (k + 1) → X₁ × X₂) i).2) = Fin.cons z.1.2.2 fun i => (z.2 i).2 := by
    funext i; refine Fin.cases ?_ (fun i => ?_) i <;> simp
  simp only [shift, both, e1, e2]

theorem left_meas : Measurable fun q : P × (X₁ × X₂) => (q.1, q.2.1) := measurable_fst.prodMk measurable_snd.fst
theorem right_meas : Measurable fun q : P × (X₁ × X₂) => (q.1, q.2.2) := measurable_fst.prodMk measurable_snd.snd

/-- **The values add.** -/
theorem value_both (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a₁ a₂ : P → ℝ} {f₁ : P × (Fin k → X₁) → ℝ} {f₂ : P × (Fin k → X₂) → ℝ}
    (h₁ : Tame b₁ a₁ f₁) (h₂ : Tame b₂ a₂ f₂) : value (κ₁.prod κ₂) k s (both f₁ f₂) = fun p => value κ₁ k s f₁ p + value κ₂ k s f₂ p := by
  induction k generalizing P with
  | zero =>
    funext p
    exact congrArg₂ (· + ·) (congrArg f₁ (Prod.ext rfl (Subsingleton.elim _ _))) (congrArg f₂ (Prod.ext rfl (Subsingleton.elim _ _)))
  | succ k ih =>
    funext p
    have e : value (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂)) = fun q : P × (X₁ × X₂) => value κ₁ k (Fin.tail s) (shift f₁) (q.1, q.2.1) + value κ₂ k (Fin.tail s) (shift f₂) (q.1, q.2.2) := by
      rw [shift_both, ih (s := Fin.tail s) (fun i => hs _) (h₁.shift.par left_meas) (h₂.shift.par right_meas),
        value_par κ₁ k (Fin.tail s) (shift f₁) fun q : P × (X₁ × X₂) => (q.1, q.2.1), value_par κ₂ k (Fin.tail s) (shift f₂) fun q : P × (X₁ × X₂) => (q.1, q.2.2)]
    simp only [value, e]
    exact ((h₁.first hb₁ hs).2 p).additive ((h₂.first hb₂ hs).2 p)

theorem value_shift_both (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a₁ a₂ : P → ℝ} {f₁ : P × (Fin (k + 1) → X₁) → ℝ} {f₂ : P × (Fin (k + 1) → X₂) → ℝ}
    (h₁ : Tame b₁ a₁ f₁) (h₂ : Tame b₂ a₂ f₂) : value (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂)) =
      fun q : P × (X₁ × X₂) => value κ₁ k (Fin.tail s) (shift f₁) (q.1, q.2.1) + value κ₂ k (Fin.tail s) (shift f₂) (q.1, q.2.2) := by
  rw [shift_both, value_both hb₁ hb₂ (s := Fin.tail s) (fun i => hs _) (h₁.shift.par left_meas) (h₂.shift.par right_meas),
    value_par κ₁ k (Fin.tail s) (shift f₁) fun q : P × (X₁ × X₂) => (q.1, q.2.1), value_par κ₂ k (Fin.tail s) (shift f₂) fun q : P × (X₁ × X₂) => (q.1, q.2.2)]

theorem turn_sum {r : ℝ} {g₁ : P × X₁ → ℝ} {g₂ : P × X₂ → ℝ} (m₁ : Measurable g₁) (m₂ : Measurable g₂) (p : P) (h₁ : FiniteStep r κ₁ fun x => g₁ (p, x)) (h₂ : FiniteStep r κ₂ fun x => g₂ (p, x)) :
    turn (κ₁.prod κ₂) r (fun q : P × (X₁ × X₂) => g₁ (q.1, q.2.1) + g₂ (q.1, q.2.2)) p = (turn κ₁ r g₁ p).prod (turn κ₂ r g₂ p) := by
  have c1 : Measurable fun q : P × (X₁ × X₂) => g₁ (q.1, q.2.1) := by
    have c := m₁.comp (left_meas (P := P) (X₁ := X₁) (X₂ := X₂))
    simp only [Function.comp_def] at c
    exact c
  have c2 : Measurable fun q : P × (X₁ × X₂) => g₂ (q.1, q.2.2) := by
    have c := m₂.comp (right_meas (P := P) (X₁ := X₁) (X₂ := X₂))
    simp only [Function.comp_def] at c
    exact c
  have e := FiniteStep.factor h₁ h₂
  have e1 := turn_apply (κ := κ₁) (u := r) m₁ p
  have e2 := turn_apply (κ := κ₂) (u := r) m₂ p
  have e3 := turn_apply (κ := κ₁.prod κ₂) (u := r) (c1.add c2) p
  rw [e1, e2, ← e]
  exact e3

theorem turn_both (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a₁ a₂ : P → ℝ} {f₁ : P × (Fin (k + 1) → X₁) → ℝ} {f₂ : P × (Fin (k + 1) → X₂) → ℝ}
    (h₁ : Tame b₁ a₁ f₁) (h₂ : Tame b₂ a₂ f₂) (p : P) : turn (κ₁.prod κ₂) (s 0) (value (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂))) p =
      (turn κ₁ (s 0) (value κ₁ k (Fin.tail s) (shift f₁)) p).prod (turn κ₂ (s 0) (value κ₂ k (Fin.tail s) (shift f₂)) p) := by
  rw [value_shift_both hb₁ hb₂ hs h₁ h₂]
  exact turn_sum (h₁.first hb₁ hs).1 (h₂.first hb₂ hs).1 p ((h₁.first hb₁ hs).2 p) ((h₂.first hb₂ hs).2 p)

section maps
variable {Y Y₁ Y₂ : Type} [MeasurableSpace Y] [MeasurableSpace Y₁] [MeasurableSpace Y₂]
theorem skew_both {σ₁ : Measure X₁} {σ₂ : Measure X₂} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂] {K : Kernel (X₁ × X₂) Y} {K₁ : Kernel X₁ Y₁} {K₂ : Kernel X₂ Y₂} [IsMarkovKernel K] [IsMarkovKernel K₁]
    [IsMarkovKernel K₂] {T : Y → Y₁ × Y₂} (hT : Measurable T) (e : ∀ x, MeasurePreserving T (K x) ((K₁ x.1).prod (K₂ x.2))) :
    MeasurePreserving (fun z : (X₁ × X₂) × Y => ((z.1.1, (T z.2).1), (z.1.2, (T z.2).2))) ((σ₁.prod σ₂) ⊗ₘ K) ((σ₁ ⊗ₘ K₁).prod (σ₂ ⊗ₘ K₂)) := by
  have m : Measurable fun z : (X₁ × X₂) × Y => ((z.1.1, (T z.2).1), (z.1.2, (T z.2).2)) :=
    (measurable_fst.fst.prodMk (hT.comp measurable_snd).fst).prodMk (measurable_fst.snd.prodMk (hT.comp measurable_snd).snd)
  refine ⟨m, (Measure.prod_eq fun U V hU hV => ?_).symm⟩
  rw [Measure.map_apply m (hU.prod hV), Measure.compProd_apply (m (hU.prod hV)), Measure.compProd_apply hU, Measure.compProd_apply hV,
    ← lintegral_prod_mul (Kernel.measurable_kernel_prodMk_left hU).aemeasurable (Kernel.measurable_kernel_prodMk_left hV).aemeasurable]
  refine lintegral_congr fun x => ?_
  rw [← Measure.prod_prod, ← (e x).map_eq, Measure.map_apply hT ((measurable_prodMk_left hU).prod (measurable_prodMk_left hV))]
  rfl

/-- Two independent pairs, regrouped. -/
theorem regroup {μ₁ : Measure Y₁} {μ₂ : Measure Y₂} [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂] :
    MeasurePreserving (fun z : (Y₁ × Y₂) × (Y₁ × Y₂) => ((z.1.1, z.2.1), (z.1.2, z.2.2))) ((μ₁.prod μ₂).prod (μ₁.prod μ₂)) ((μ₁.prod μ₁).prod (μ₂.prod μ₂)) := by
  have h := skew_both (σ₁ := μ₁) (σ₂ := μ₂) (K := Kernel.const (Y₁ × Y₂) (μ₁.prod μ₂)) (K₁ := Kernel.const Y₁ μ₁) (K₂ := Kernel.const Y₂ μ₂) (T := id) measurable_id fun x => MeasurePreserving.id _
  rwa [Measure.compProd_const, Measure.compProd_const, Measure.compProd_const] at h
end maps

theorem unzip_meas {k : ℕ} : Measurable fun z : Fin k → X₁ × X₂ => ((fun i => (z i).1, fun i => (z i).2) : (Fin k → X₁) × (Fin k → X₂)) :=
  (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst).prodMk (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd)

/-- **One branch.** -/
theorem lane_both (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a₁ a₂ : P → ℝ} {f₁ : P × (Fin k → X₁) → ℝ} {f₂ : P × (Fin k → X₂) → ℝ}
    (h₁ : Tame b₁ a₁ f₁) (h₂ : Tame b₂ a₂ f₂) (p : P) : MeasurePreserving (fun z : Fin k → X₁ × X₂ => ((fun i => (z i).1, fun i => (z i).2) : (Fin k → X₁) × (Fin k → X₂)))
      (lane (κ₁.prod κ₂) k s (both f₁ f₂) p) ((lane κ₁ k s f₁ p).prod (lane κ₂ k s f₂ p)) := by
  induction k generalizing P with
  | zero =>
    refine ⟨unzip_meas, ?_⟩
    rw [lane, lane, lane, Kernel.const_apply, Kernel.const_apply, Kernel.const_apply, Measure.map_dirac' unzip_meas, Measure.dirac_prod_dirac]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hb := hb₁.both hb₂
    have h := h₁.both h₂
    have hs' : ∀ i, 0 < Fin.tail s i := fun i => hs _
    have M := h.shift.lane hb hs'
    have M1 := h₁.shift.lane hb₁ hs'
    have M2 := h₂.shift.lane hb₂ hs'
    have T := h.turn hb hs
    have T1 := h₁.turn hb₁ hs
    have T2 := h₂.turn hb₂ hs
    have L1 := h₁.lane hb₁ hs
    have L2 := h₂.lane hb₂ hs
    have c := (lane_cons hb₁ hs h₁ p).prod (lane_cons hb₂ hs h₂ p)
    have q := skew_both (σ₁ := turn κ₁ (s 0) (value κ₁ k (Fin.tail s) (shift f₁)) p) (σ₂ := turn κ₂ (s 0) (value κ₂ k (Fin.tail s) (shift f₂)) p)
      (K := atParent (lane (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂))) p) (K₁ := atParent (lane κ₁ k (Fin.tail s) (shift f₁)) p) (K₂ := atParent (lane κ₂ k (Fin.tail s) (shift f₂)) p)
      (unzip_meas (X₁ := X₁) (X₂ := X₂) (k := k)) fun x => by
        have r := ih (s := Fin.tail s) hs' (h₁.shift.par (left_meas (X₂ := X₂))) (h₂.shift.par (right_meas (X₁ := X₁))) (p, x)
        rw [lane_par hb₁ hs' h₁.shift left_meas, lane_par hb₂ hs' h₂.shift right_meas, ← shift_both] at r
        exact r
    rw [← turn_both hb₁ hb₂ hs h₁ h₂] at q
    refine through (lane_cons hb hs h p) c q unzip_meas fun z => Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem unzip_two {k : ℕ} : Measurable fun z : (Fin k → X₁ × X₂) × (Fin k → X₁ × X₂) =>
    (((fun i => (z.1 i).1, fun i => (z.2 i).1), (fun i => (z.1 i).2, fun i => (z.2 i).2)) : ((Fin k → X₁) × (Fin k → X₁)) × ((Fin k → X₂) × (Fin k → X₂))) := by
  have m1 := (unzip_meas (X₁ := X₁) (X₂ := X₂) (k := k)).comp (measurable_fst : Measurable (Prod.fst : (Fin k → X₁ × X₂) × (Fin k → X₁ × X₂) → _))
  have m2 := (unzip_meas (X₁ := X₁) (X₂ := X₂) (k := k)).comp (measurable_snd : Measurable (Prod.snd : (Fin k → X₁ × X₂) × (Fin k → X₁ × X₂) → _))
  exact (m1.fst.prodMk m2.fst).prodMk (m1.snd.prodMk m2.snd)

/-- **Two branches.** -/
theorem lanes_both (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a₁ a₂ : P → ℝ} {f₁ : P × (Fin k → X₁) → ℝ} {f₂ : P × (Fin k → X₂) → ℝ}
    (h₁ : Tame b₁ a₁ f₁) (h₂ : Tame b₂ a₂ f₂) (n : ℕ) (p : P) : MeasurePreserving (fun z : (Fin k → X₁ × X₂) × (Fin k → X₁ × X₂) =>
      (((fun i => (z.1 i).1, fun i => (z.2 i).1), (fun i => (z.1 i).2, fun i => (z.2 i).2)) : ((Fin k → X₁) × (Fin k → X₁)) × ((Fin k → X₂) × (Fin k → X₂))))
      (lanes (κ₁.prod κ₂) k s (both f₁ f₂) n p) ((lanes κ₁ k s f₁ n p).prod (lanes κ₂ k s f₂ n p)) := by
  induction k generalizing P n with
  | zero =>
    refine ⟨unzip_two, ?_⟩
    rw [lanes, lanes, lanes, Kernel.const_apply, Kernel.const_apply, Kernel.const_apply, Measure.map_dirac' unzip_two, Measure.dirac_prod_dirac]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hb := hb₁.both hb₂
    have h := h₁.both h₂
    cases n with
    | zero =>
      have L := h.lane hb hs
      have L1 := h₁.lane hb₁ hs
      have L2 := h₂.lane hb₂ hs
      rw [lanes_zero hb hs h, lanes_zero hb₁ hs h₁, lanes_zero hb₂ hs h₂]
      have q := lane_both hb₁ hb₂ hs h₁ h₂ p
      exact regroup.comp (q.prod q)
    | succ n =>
      have hs' : ∀ i, 0 < Fin.tail s i := fun i => hs _
      have M := h.shift.lanes hb hs' n
      have M1 := h₁.shift.lanes hb₁ hs' n
      have M2 := h₂.shift.lanes hb₂ hs' n
      have T := h.turn hb hs
      have T1 := h₁.turn hb₁ hs
      have T2 := h₂.turn hb₂ hs
      have L1 := h₁.lanes hb₁ hs (n + 1)
      have L2 := h₂.lanes hb₂ hs (n + 1)
      have c := (lanes_cons hb₁ hs h₁ n p).prod (lanes_cons hb₂ hs h₂ n p)
      have q := skew_both (σ₁ := turn κ₁ (s 0) (value κ₁ k (Fin.tail s) (shift f₁)) p) (σ₂ := turn κ₂ (s 0) (value κ₂ k (Fin.tail s) (shift f₂)) p)
        (K := atParent (lanes (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂)) n) p) (K₁ := atParent (lanes κ₁ k (Fin.tail s) (shift f₁) n) p)
        (K₂ := atParent (lanes κ₂ k (Fin.tail s) (shift f₂) n) p) (unzip_two (X₁ := X₁) (X₂ := X₂) (k := k)) fun x => by
          have r := ih (s := Fin.tail s) hs' (h₁.shift.par (left_meas (X₂ := X₂))) (h₂.shift.par (right_meas (X₁ := X₁))) n (p, x)
          rw [lanes_par hb₁ hs' h₁.shift left_meas, lanes_par hb₂ hs' h₂.shift right_meas, ← shift_both] at r
          exact r
      rw [← turn_both hb₁ hb₂ hs h₁ h₂] at q
      refine through (lanes_cons hb hs h n p) c q unzip_two fun z => Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) (Prod.ext (funext fun i => ?_) (funext fun i => ?_)) <;>
        refine Fin.cases ?_ (fun i => ?_) i <;> simp
end Projection.Gibbs
#print axioms Projection.Gibbs.value_both
#print axioms Projection.Gibbs.lane_both
#print axioms Projection.Gibbs.lanes_both
