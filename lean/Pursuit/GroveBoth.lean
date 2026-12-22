import Pursuit.BranchAdd
import Pursuit.Grove
/-! **The marks on the whole tree for changed marks.** Marks can be mapped to a factor. For a sum of two
energies of independent marks the two families of marks are independent. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X X' X₁ X₂ P : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace X₁] [MeasurableSpace X₂] [MeasurableSpace P]
  {κ : Measure X} {κ' : Measure X'} {κ₁ : Measure X₁} {κ₂ : Measure X₂} [IsProbabilityMeasure κ] [IsProbabilityMeasure κ'] [IsProbabilityMeasure κ₁] [IsProbabilityMeasure κ₂]
  {b : X → ℝ} {b' : X' → ℝ} {b₁ : X₁ → ℝ} {b₂ : X₂ → ℝ}

/-- Changed common data. -/
theorem grove_par (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {Q : Type} [MeasurableSpace Q] {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) {u : Q → P}
    (hu : Measurable u) (q : Q) : grove κ k s (fun z : Q × (Fin k → X) => f (u z.1, z.2)) q = grove κ k s f (u q) := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    have hu' : Measurable fun z : Q × X => (u z.1, z.2) := (hu.comp measurable_fst).prodMk measurable_snd
    have hs' : ∀ i, 0 < Fin.tail s i := fun i => hs _
    have T1 := hf.turn hb hs
    have T2 := (hf.par hu).turn hb hs
    have G1 := hf.shift.grove hb hs'
    have G2 := (hf.par hu).shift.grove hb hs'
    have e1 : turn κ (s 0) (value κ k (Fin.tail s) (shift fun z : Q × (Fin (k + 1) → X) => f (u z.1, z.2))) q = turn κ (s 0) (value κ k (Fin.tail s) (shift f)) (u q) := by
      rw [← turn_par (hf.first hb hs).1 hu q, ← value_par κ k (Fin.tail s) (shift f) fun z : Q × X => (u z.1, z.2)]; rfl
    have e2 : atParent (grove κ k (Fin.tail s) (shift fun z : Q × (Fin (k + 1) → X) => f (u z.1, z.2))) q = atParent (grove κ k (Fin.tail s) (shift f)) (u q) :=
      Kernel.ext fun x => ih (s := Fin.tail s) hs' hf.shift hu' (q, x)
    rw [← (grove_cons s f (u q)).map_eq, ← (grove_cons s (fun z : Q × (Fin (k + 1) → X) => f (u z.1, z.2)) q).map_eq]
    simp only [e1, e2]

theorem leaf_meas {k : ℕ} {π : X → X'} (hπ : Measurable π) : Measurable fun (m : (Fin k → ℕ) → Fin k → X) c i => π (m c i) :=
  measurable_pi_lambda _ fun c => (all_meas hπ).comp (measurable_pi_apply c)

/-- **Marks mapped to a factor.** -/
theorem grove_comp (hb : Light κ' b') {π : X → X'} (hπ : MeasurePreserving π κ κ') {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X') → ℝ}
    (hf : Tame b' a f) (p : P) : MeasurePreserving (fun m c i => π (m c i)) (grove κ k s (fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) p) (grove κ' k s f p) := by
  induction k generalizing P with
  | zero =>
    refine ⟨leaf_meas hπ.measurable, ?_⟩
    rw [grove, grove, Kernel.const_apply, Kernel.const_apply, Measure.map_dirac' (leaf_meas hπ.measurable)]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hc := hb.comp hπ
    have hF := hf.comp hπ.measurable
    have hs' : ∀ i, 0 < Fin.tail s i := fun i => hs _
    have mk := mark_meas (P := P) hπ.measurable
    have M1 := hF.shift.grove hc hs'
    have M2 := hf.shift.grove hb hs'
    have T1 := hF.turn hc hs
    have T2 := hf.turn hb hs
    have t := turn_comp (r := s 0) (hf.first hb hs).1 hπ p
    rw [← value_shift hb hπ hs hf] at t
    have q := skew t (K := atParent (grove κ k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i)))) p) (K' := atParent (grove κ' k (Fin.tail s) (shift f)) p)
      (T := fun (m : (Fin k → ℕ) → Fin k → X) c i => π (m c i)) (fun x => by
        have q := ih (s := Fin.tail s) hs' (hf.shift.par mk) (p, x)
        rw [grove_par hb hs' hf.shift mk] at q
        change MeasurePreserving _ (grove κ k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) (p, x)) _
        rw [shift_comp]
        exact q) (leaf_meas hπ.measurable)
    refine through (grove_cons s (fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) p) (grove_cons s f p) (Rank.copies_mp q) (leaf_meas hπ.measurable) fun z => ?_
    funext c i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [fanout, Rank.copies]

theorem unzip_all {k : ℕ} : Measurable fun m : (Fin k → ℕ) → Fin k → X₁ × X₂ => ((fun c i => (m c i).1, fun c i => (m c i).2) : ((Fin k → ℕ) → Fin k → X₁) × ((Fin k → ℕ) → Fin k → X₂)) :=
  (leaf_meas measurable_fst).prodMk (leaf_meas measurable_snd)

/-- **Independent marks.** -/
theorem grove_both (hb₁ : Light κ₁ b₁) (hb₂ : Light κ₂ b₂) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a₁ a₂ : P → ℝ} {f₁ : P × (Fin k → X₁) → ℝ} {f₂ : P × (Fin k → X₂) → ℝ}
    (h₁ : Tame b₁ a₁ f₁) (h₂ : Tame b₂ a₂ f₂) (p : P) :
    MeasurePreserving (fun m : (Fin k → ℕ) → Fin k → X₁ × X₂ => ((fun c i => (m c i).1, fun c i => (m c i).2) : ((Fin k → ℕ) → Fin k → X₁) × ((Fin k → ℕ) → Fin k → X₂)))
      (grove (κ₁.prod κ₂) k s (both f₁ f₂) p) ((grove κ₁ k s f₁ p).prod (grove κ₂ k s f₂ p)) := by
  induction k generalizing P with
  | zero =>
    refine ⟨unzip_all, ?_⟩
    rw [grove, grove, grove, Kernel.const_apply, Kernel.const_apply, Kernel.const_apply, Measure.map_dirac' unzip_all, Measure.dirac_prod_dirac]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hb := hb₁.both hb₂
    have h := h₁.both h₂
    have hs' : ∀ i, 0 < Fin.tail s i := fun i => hs _
    have M := h.shift.grove hb hs'
    have M1 := h₁.shift.grove hb₁ hs'
    have M2 := h₂.shift.grove hb₂ hs'
    have T := h.turn hb hs
    have T1 := h₁.turn hb₁ hs
    have T2 := h₂.turn hb₂ hs
    have L1 := h₁.grove hb₁ hs
    have L2 := h₂.grove hb₂ hs
    have c := (grove_cons (κ := κ₁) s f₁ p).prod (grove_cons (κ := κ₂) s f₂ p)
    have q := skew_both (σ₁ := turn κ₁ (s 0) (value κ₁ k (Fin.tail s) (shift f₁)) p) (σ₂ := turn κ₂ (s 0) (value κ₂ k (Fin.tail s) (shift f₂)) p)
      (K := atParent (grove (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂))) p) (K₁ := atParent (grove κ₁ k (Fin.tail s) (shift f₁)) p) (K₂ := atParent (grove κ₂ k (Fin.tail s) (shift f₂)) p)
      (unzip_all (X₁ := X₁) (X₂ := X₂) (k := k)) fun x => by
        have r := ih (s := Fin.tail s) hs' (h₁.shift.par (left_meas (X₂ := X₂))) (h₂.shift.par (right_meas (X₁ := X₁))) (p, x)
        rw [grove_par hb₁ hs' h₁.shift left_meas, grove_par hb₂ hs' h₂.shift right_meas, ← shift_both] at r
        exact r
    have tb := turn_both hb₁ hb₂ hs h₁ h₂ p
    have q' : MeasurePreserving (fun z : (X₁ × X₂) × ((Fin k → ℕ) → Fin k → X₁ × X₂) => ((z.1.1, fun c i => (z.2 c i).1), (z.1.2, fun c i => (z.2 c i).2)))
        (turn (κ₁.prod κ₂) (s 0) (value (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂))) p ⊗ₘ atParent (grove (κ₁.prod κ₂) k (Fin.tail s) (shift (both f₁ f₂))) p)
        ((turn κ₁ (s 0) (value κ₁ k (Fin.tail s) (shift f₁)) p ⊗ₘ atParent (grove κ₁ k (Fin.tail s) (shift f₁)) p).prod
          (turn κ₂ (s 0) (value κ₂ k (Fin.tail s) (shift f₂)) p ⊗ₘ atParent (grove κ₂ k (Fin.tail s) (shift f₂)) p)) := by
      rw [tb]; exact q
    refine through (grove_cons s (both f₁ f₂) p) c (Rank.unzip.comp (Rank.copies_mp q')) unzip_all fun z => ?_
    refine Prod.ext (funext fun c => funext fun i => ?_) (funext fun c => funext fun i => ?_) <;>
      refine Fin.cases ?_ (fun i => ?_) i <;> simp [fanout, Rank.copies, MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]

/-- The marks of all leaves mapped to a factor. -/
theorem Allfold.comp {A B J : Type} [MeasurableSpace A] [MeasurableSpace B] {t : ℝ} (hb : Light κ' b') {π : X → X'} (hπ : MeasurePreserving π κ κ') {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i)
    {a : P → ℝ} {f : P × (Fin k → X') → ℝ} (hf : Tame b' a f) {d : Family P A B t} {e : J → Fin k → ℕ} {br : J → A → Fin k → X}
    (h : Allfold κ s d e br fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) : Allfold κ' s d e (fun j a i => π (br j a i)) f := by
  intro p
  have G := (hf.comp hπ.measurable).grove (hb.comp hπ) hs
  have G' := hf.grove hb hs
  have m : Measurable fun (m : J → Fin k → X) j i => π (m j i) := measurable_pi_lambda _ fun j => (all_meas hπ.measurable).comp (measurable_pi_apply j)
  have g := grove_comp hb hπ hs hf p
  have q : MeasurePreserving (fun (m : J → Fin k → X) j i => π (m j i)) ((grove κ k s (fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) p).map (pick e)) ((grove κ' k s f p).map (pick e)) := by
    refine ⟨m, ?_⟩
    rw [Measure.map_map m (pick_meas e), ← g.map_eq, Measure.map_map (pick_meas e) g.measurable]
    rfl
  have p1 : IsProbabilityMeasure ((grove κ k s (fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) p).map (pick e)) := Measure.isProbabilityMeasure_map (pick_meas e).aemeasurable
  have p2 : IsProbabilityMeasure ((grove κ' k s f p).map (pick e)) := Measure.isProbabilityMeasure_map (pick_meas e).aemeasurable
  exact ((MeasurePreserving.id _).prod q).comp (h p)
end Projection.Gibbs
#print axioms Projection.Gibbs.grove_comp
#print axioms Projection.Gibbs.grove_both
#print axioms Projection.Gibbs.Allfold.comp
