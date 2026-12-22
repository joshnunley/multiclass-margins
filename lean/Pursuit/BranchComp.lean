import Pursuit.Branches
/-! **The recursion and the laws of the branches for changed marks.** Marks can be mapped to a factor.
For a sum of two energies of independent marks the values add, and the laws of the marks are products. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
variable {X X' P : Type} [MeasurableSpace X] [MeasurableSpace X'] [MeasurableSpace P] {κ : Measure X} {κ' : Measure X'}

theorem Light.comp {b : X' → ℝ} (h : Light κ' b) {π : X → X'} (hπ : MeasurePreserving π κ κ') : Light κ fun x => b (π x) :=
  ⟨h.meas.comp hπ.measurable, fun _ => h.nonneg _, fun s => hπ.integrable_comp_of_integrable (h.fin s)⟩

theorem Tame.comp {k : ℕ} {b : X' → ℝ} {a : P → ℝ} {f : P × (Fin k → X') → ℝ} (h : Tame b a f) {π : X → X'} (hπ : Measurable π) :
    Tame (fun x => b (π x)) a fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i)) where
  meas := h.meas.comp (measurable_fst.prodMk (measurable_pi_lambda _ fun i => hπ.comp ((measurable_pi_apply i).comp measurable_snd)))
  grow p _ := h.grow p _

/-- Changed common data. -/
theorem Tame.par {Q : Type} [MeasurableSpace Q] {k : ℕ} {b : X → ℝ} {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (h : Tame b a f) {u : Q → P} (hu : Measurable u) :
    Tame b (fun q => a (u q)) fun z : Q × (Fin k → X) => f (u z.1, z.2) where
  meas := h.meas.comp ((hu.comp measurable_fst).prodMk measurable_snd)
  grow q _ := h.grow (u q) _

/-- The recursion with changed common data. -/
theorem value_par (κ' : Measure X') (k : ℕ) (r : Fin k → ℝ) {Q Q' : Type} (g : Q' × (Fin k → X') → ℝ) (u : Q → Q') :
    value κ' k r (fun z : Q × (Fin k → X') => g (u z.1, z.2)) = fun q => value κ' k r g (u q) := by
  induction k generalizing Q Q' with
  | zero => rfl
  | succ k ih =>
    funext q
    have := ih (Fin.tail r) (Q := Q × X') (Q' := Q' × X') (shift g) fun q => (u q.1, q.2)
    simp only [value]
    congr 1
    funext x
    exact congrFun this (q, x)

theorem up_comp {π : X → X'} (hπ : MeasurePreserving π κ κ') (u : ℝ) {g : X' → ℝ} (hg : Measurable g) : up u κ (fun x => g (π x)) = up u κ' g := by
  have mm : Measurable fun x => Real.exp (u * g x) := (hg.const_mul _).exp
  have q := integral_map (μ := κ) hπ.measurable.aemeasurable mm.aestronglyMeasurable
  rw [hπ.map_eq] at q
  unfold up Z
  rw [q]

theorem shift_comp {k : ℕ} (f : P × (Fin (k + 1) → X') → ℝ) (π : X → X') : shift (fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) =
    fun z : (P × X) × (Fin k → X) => shift f ((z.1.1, π z.1.2), fun i => π (z.2 i)) := by
  funext z
  refine congrArg f (Prod.ext rfl (funext fun i => ?_))
  refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem mark_meas {π : X → X'} (hπ : Measurable π) : Measurable fun q : P × X => (q.1, π q.2) := measurable_fst.prodMk (hπ.comp measurable_snd)

/-- The recursion depends only on the law of the marks used. -/
theorem value_comp {b : X' → ℝ} (hb : Light κ' b) {π : X → X'} (hπ : MeasurePreserving π κ κ') [IsProbabilityMeasure κ'] (k : ℕ) (s : Fin k → ℝ) (hs : ∀ i, 0 < s i)
    {P : Type} [MeasurableSpace P] {a : P → ℝ} {f : P × (Fin k → X') → ℝ} (hf : Tame b a f) :
    value κ k s (fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) = value κ' k s f := by
  induction k generalizing P with
  | zero => funext p; exact congrArg f (Prod.ext rfl (Subsingleton.elim _ _))
  | succ k ih =>
    funext p
    have e : value κ k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) = fun q : P × X => value κ' k (Fin.tail s) (shift f) (q.1, π q.2) := by
      rw [shift_comp]
      exact (ih (Fin.tail s) (fun i => hs _) (hf.shift.par (mark_meas hπ.measurable))).trans (value_par κ' k (Fin.tail s) (shift f) fun q : P × X => (q.1, π q.2))
    simp only [value, e]
    exact up_comp hπ (s 0) ((hf.first hb hs).1.comp measurable_prodMk_left)

/-! Laws. -/
section maps
variable {Y Y' : Type} [MeasurableSpace Y] [MeasurableSpace Y']

theorem skew {σ : Measure X} {σ' : Measure X'} [SFinite σ] [SFinite σ'] {K : Kernel X Y} {K' : Kernel X' Y'} [IsMarkovKernel K] [IsMarkovKernel K'] {π : X → X'} {T : Y → Y'}
    (hπ : MeasurePreserving π σ σ') (e : ∀ x, MeasurePreserving T (K x) (K' (π x))) (hT : Measurable T) : MeasurePreserving (fun z : X × Y => (π z.1, T z.2)) (σ ⊗ₘ K) (σ' ⊗ₘ K') := by
  have m : Measurable fun z : X × Y => (π z.1, T z.2) := (hπ.measurable.comp measurable_fst).prodMk (hT.comp measurable_snd)
  refine ⟨m, Measure.ext fun U hU => ?_⟩
  rw [Measure.map_apply m hU, Measure.compProd_apply (m hU), Measure.compProd_apply hU, ← hπ.lintegral_comp (Kernel.measurable_kernel_prodMk_left hU)]
  refine lintegral_congr fun x => ?_
  rw [← (e x).map_eq, Measure.map_apply hT (measurable_prodMk_left hU)]
  rfl

theorem through {μ : Measure X} {ν : Measure Y} {μ' : Measure X'} {ν' : Measure Y'} {c : X → Y} {c' : X' → Y'} {T : X → X'} {S : Y → Y'}
    (h : MeasurePreserving c μ ν) (h' : MeasurePreserving c' μ' ν') (hT : MeasurePreserving T μ μ') (hS : Measurable S) (e : ∀ x, S (c x) = c' (T x)) : MeasurePreserving S ν ν' := by
  refine ⟨hS, ?_⟩
  rw [← h.map_eq, Measure.map_map hS h.measurable, ← h'.map_eq, ← hT.map_eq, Measure.map_map h'.measurable hT.measurable]
  congr 1
  funext x
  exact e x
end maps

variable [IsProbabilityMeasure κ] [IsProbabilityMeasure κ'] {b : X → ℝ} {b' : X' → ℝ}

theorem lane_cons (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) (p : P) :
    MeasurePreserving (fun z : X × (Fin k → X) => (Fin.cons z.1 z.2 : Fin (k + 1) → X))
      (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lane κ k (Fin.tail s) (shift f)) p) (lane κ (k + 1) s f p) := ⟨cons_meas, (lane_succ hb hs hf p).symm⟩

theorem lanes_cons (hb : Light κ b) {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X) → ℝ} (hf : Tame b a f) (n : ℕ) (p : P) :
    MeasurePreserving (fun z : X × ((Fin k → X) × (Fin k → X)) => ((Fin.cons z.1 z.2.1, Fin.cons z.1 z.2.2) : (Fin (k + 1) → X) × (Fin (k + 1) → X)))
      (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p ⊗ₘ atParent (lanes κ k (Fin.tail s) (shift f) n) p) (lanes κ (k + 1) s f (n + 1) p) := ⟨cons_two, (lanes_succ hb hs hf n p).symm⟩

theorem turn_par {Q : Type} [MeasurableSpace Q] {r : ℝ} {g : P × X → ℝ} (hg : Measurable g) {u : Q → P} (hu : Measurable u) (q : Q) :
    turn κ r (fun z : Q × X => g (u z.1, z.2)) q = turn κ r g (u q) := by
  have m : Measurable fun z : Q × X => g (u z.1, z.2) := hg.comp ((hu.comp measurable_fst).prodMk measurable_snd)
  rw [turn_apply hg, turn_apply m]

/-- The laws of the branches with changed common data. -/
theorem lane_par (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {Q : Type} [MeasurableSpace Q] {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) {u : Q → P}
    (hu : Measurable u) (q : Q) : lane κ k s (fun z : Q × (Fin k → X) => f (u z.1, z.2)) q = lane κ k s f (u q) := by
  induction k generalizing P Q with
  | zero => rfl
  | succ k ih =>
    have hu' : Measurable fun z : Q × X => (u z.1, z.2) := (hu.comp measurable_fst).prodMk measurable_snd
    have e1 : turn κ (s 0) (value κ k (Fin.tail s) (shift fun z : Q × (Fin (k + 1) → X) => f (u z.1, z.2))) q = turn κ (s 0) (value κ k (Fin.tail s) (shift f)) (u q) := by
      rw [← turn_par (hf.first hb hs).1 hu q, ← value_par κ k (Fin.tail s) (shift f) fun z : Q × X => (u z.1, z.2)]; rfl
    have e2 : atParent (lane κ k (Fin.tail s) (shift fun z : Q × (Fin (k + 1) → X) => f (u z.1, z.2))) q = atParent (lane κ k (Fin.tail s) (shift f)) (u q) :=
      Kernel.ext fun x => ih (s := Fin.tail s) (fun i => hs _) hf.shift hu' (q, x)
    rw [lane_succ hb hs (hf.par hu), lane_succ hb hs hf, e1, e2]

theorem lanes_par (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {Q : Type} [MeasurableSpace Q] {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) {u : Q → P}
    (hu : Measurable u) (n : ℕ) (q : Q) : lanes κ k s (fun z : Q × (Fin k → X) => f (u z.1, z.2)) n q = lanes κ k s f n (u q) := by
  induction k generalizing P Q n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => rw [lanes_zero hb hs (hf.par hu), lanes_zero hb hs hf, lane_par hb hs hf hu]
    | succ n =>
      have hu' : Measurable fun z : Q × X => (u z.1, z.2) := (hu.comp measurable_fst).prodMk measurable_snd
      have e1 : turn κ (s 0) (value κ k (Fin.tail s) (shift fun z : Q × (Fin (k + 1) → X) => f (u z.1, z.2))) q = turn κ (s 0) (value κ k (Fin.tail s) (shift f)) (u q) := by
        rw [← turn_par (hf.first hb hs).1 hu q, ← value_par κ k (Fin.tail s) (shift f) fun z : Q × X => (u z.1, z.2)]; rfl
      have e2 : atParent (lanes κ k (Fin.tail s) (shift fun z : Q × (Fin (k + 1) → X) => f (u z.1, z.2)) n) q = atParent (lanes κ k (Fin.tail s) (shift f) n) (u q) :=
        Kernel.ext fun x => ih (s := Fin.tail s) (fun i => hs _) hf.shift hu' n (q, x)
      rw [lanes_succ hb hs (hf.par hu), lanes_succ hb hs hf, e1, e2]

/-! Marks mapped to a factor. -/
theorem turn_comp {r : ℝ} {g : P × X' → ℝ} (hg : Measurable g) {π : X → X'} (hπ : MeasurePreserving π κ κ') (p : P) :
    MeasurePreserving π (turn κ r (fun z : P × X => g (z.1, π z.2)) p) (turn κ' r g p) := by
  have mg : Measurable fun x => g (p, x) := hg.comp measurable_prodMk_left
  have m : Measurable fun z : P × X => g (z.1, π z.2) := hg.comp (mark_meas hπ.measurable)
  rw [turn_apply hg, turn_apply m]
  have mD : Measurable fun x => ENNReal.ofReal (Real.exp (r * delta r κ' (fun x => g (p, x)) x)) := ((mg.sub_const _).const_mul _).exp.ennreal_ofReal
  refine ⟨hπ.measurable, Measure.ext fun U hU => ?_⟩
  rw [Measure.map_apply hπ.measurable hU, law, law, withDensity_apply _ (hπ.measurable hU), withDensity_apply _ hU, ← hπ.setLIntegral_comp_preimage hU mD]
  simp only [delta, up_comp hπ r mg]

theorem value_shift (hb : Light κ' b') {π : X → X'} (hπ : MeasurePreserving π κ κ') {k : ℕ} {s : Fin (k + 1) → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin (k + 1) → X') → ℝ}
    (hf : Tame b' a f) : value κ k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) = fun q : P × X => value κ' k (Fin.tail s) (shift f) (q.1, π q.2) := by
  rw [shift_comp]
  exact (value_comp hb hπ k (Fin.tail s) (fun i => hs _) (hf.shift.par (mark_meas hπ.measurable))).trans (value_par κ' k (Fin.tail s) (shift f) fun q : P × X => (q.1, π q.2))

theorem all_meas {k : ℕ} {π : X → X'} (hπ : Measurable π) : Measurable fun (z : Fin k → X) i => π (z i) := measurable_pi_lambda _ fun i => hπ.comp (measurable_pi_apply i)

theorem lane_comp (hb : Light κ' b') {π : X → X'} (hπ : MeasurePreserving π κ κ') {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X') → ℝ}
    (hf : Tame b' a f) (p : P) : MeasurePreserving (fun z i => π (z i)) (lane κ k s (fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) p) (lane κ' k s f p) := by
  induction k generalizing P with
  | zero =>
    refine ⟨all_meas hπ.measurable, ?_⟩
    rw [lane, lane, Kernel.const_apply, Kernel.const_apply, Measure.map_dirac' (all_meas hπ.measurable)]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hc := hb.comp hπ
    have hF := hf.comp hπ.measurable
    have mk := mark_meas (P := P) hπ.measurable
    have M1 := hF.shift.lane hc (s := Fin.tail s) fun i => hs _
    have M2 := hf.shift.lane hb (s := Fin.tail s) fun i => hs _
    have T1 := hF.turn hc hs
    have T2 := hf.turn hb hs
    have t := turn_comp (r := s 0) (hf.first hb hs).1 hπ p
    rw [← value_shift hb hπ hs hf] at t
    refine through (lane_cons hc hs hF p) (lane_cons hb hs hf p) (skew t (T := fun z i => π (z i)) (fun x => ?_) (all_meas hπ.measurable)) (all_meas hπ.measurable) fun z => ?_
    · have q := ih (s := Fin.tail s) (fun i => hs _) (hf.shift.par mk) (p, x)
      rw [lane_par hb (s := Fin.tail s) (fun i => hs _) hf.shift mk] at q
      change MeasurePreserving _ (lane κ k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) (p, x)) _
      rw [shift_comp]
      exact q
    · funext i
      refine Fin.cases ?_ (fun i => ?_) i <;> simp

theorem lanes_comp (hb : Light κ' b') {π : X → X'} (hπ : MeasurePreserving π κ κ') {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X') → ℝ}
    (hf : Tame b' a f) (n : ℕ) (p : P) : MeasurePreserving (fun z : (Fin k → X) × (Fin k → X) => ((fun i => π (z.1 i), fun i => π (z.2 i)) : (Fin k → X') × (Fin k → X')))
      (lanes κ k s (fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) n p) (lanes κ' k s f n p) := by
  have m2 {k : ℕ} : Measurable (fun z : (Fin k → X) × (Fin k → X) => ((fun i => π (z.1 i), fun i => π (z.2 i)) : (Fin k → X') × (Fin k → X'))) :=
    ((all_meas hπ.measurable).comp measurable_fst).prodMk ((all_meas hπ.measurable).comp measurable_snd)
  have hc := hb.comp hπ
  induction k generalizing P n with
  | zero =>
    refine ⟨m2, ?_⟩
    rw [lanes, lanes, Kernel.const_apply, Kernel.const_apply, Measure.map_dirac' m2]
    congr 1
    exact Subsingleton.elim _ _
  | succ k ih =>
    have hF := hf.comp hπ.measurable
    cases n with
    | zero =>
      have := hF.lane hc hs
      have := hf.lane hb hs
      rw [lanes_zero hc hs hF, lanes_zero hb hs hf]
      exact (lane_comp hb hπ hs hf p).prod (lane_comp hb hπ hs hf p)
    | succ n =>
      have mk := mark_meas (P := P) hπ.measurable
      have M1 := hF.shift.lanes hc (s := Fin.tail s) (fun i => hs _) n
      have M2 := hf.shift.lanes hb (s := Fin.tail s) (fun i => hs _) n
      have T1 := hF.turn hc hs
      have T2 := hf.turn hb hs
      have t := turn_comp (r := s 0) (hf.first hb hs).1 hπ p
      rw [← value_shift hb hπ hs hf] at t
      refine through (lanes_cons hc hs hF n p) (lanes_cons hb hs hf n p) (skew t (T := fun z : (Fin k → X) × (Fin k → X) => ((fun i => π (z.1 i), fun i => π (z.2 i)) : (Fin k → X') × (Fin k → X'))) (fun x => ?_) m2) m2 fun z => ?_
      · have q := ih (s := Fin.tail s) (fun i => hs _) (hf.shift.par mk) n (p, x)
        rw [lanes_par hb (s := Fin.tail s) (fun i => hs _) hf.shift mk] at q
        change MeasurePreserving _ (lanes κ k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → X) => f (z.1, fun i => π (z.2 i))) n (p, x)) _
        rw [shift_comp]
        exact q
      · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> refine Fin.cases ?_ (fun i => ?_) i <;> simp

/-- The two laws for the marks of a tree mapped to a factor. -/
theorem Twofold.comp {A B J : Type} [MeasurableSpace A] [MeasurableSpace B] {t : ℝ} (hb : Light κ' b') {π : X → X'} (hπ : MeasurePreserving π κ κ') {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i)
    {a : P → ℝ} {f : P × (Fin k → X') → ℝ} (hf : Tame b' a f) {d : Family P A B t} {dist : J → J → ℕ} {br : J → A → Fin k → X}
    (h : Twofold κ s d dist br fun z : P × (Fin k → X) => f (z.1, fun i => π (z.2 i))) : Twofold κ' s d dist (fun j a i => π (br j a i)) f := by
  have hc := hb.comp hπ
  have hF := hf.comp hπ.measurable
  refine ⟨fun p i => ?_, fun p i j => ?_⟩
  · have := hF.lane hc hs
    have := hf.lane hb hs
    exact ((MeasurePreserving.id _).prod (lane_comp hb hπ hs hf p)).comp (h.one p i)
  · have := hF.lanes hc hs (dist i j)
    have := hf.lanes hb hs (dist i j)
    exact ((MeasurePreserving.id _).prod (lanes_comp hb hπ hs hf _ p)).comp (h.two p i j)
end Projection.Gibbs
#print axioms Projection.Gibbs.value_comp
#print axioms Projection.Gibbs.lanes_comp
#print axioms Projection.Gibbs.Twofold.comp
