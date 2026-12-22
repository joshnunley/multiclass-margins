import Pursuit.TurnedAll
import Pursuit.RungFree
import Pursuit.Climb
/-! **Averages do not depend on the tree used.** If an energy depends on the marks, the common data and
the state only through some of their parts, then averages of functions of the common depth and of these
parts of the states can be computed with a tree that has only these marks. The mean log normalizers
agree up to the constant of the tree. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Observation

section laws
variable {X P : Type} [MeasurableSpace X] [MeasurableSpace P] {κ : Measure X} [IsProbabilityMeasure κ] {b : X → ℝ}

/-- The first of two branches, and the second, has the law of one branch. -/
theorem lanes_one (hb : Light κ b) {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) {a : P → ℝ} {f : P × (Fin k → X) → ℝ} (hf : Tame b a f) (n : ℕ) (p : P) :
    MeasurePreserving Prod.fst (lanes κ k s f n p) (lane κ k s f p) ∧ MeasurePreserving Prod.snd (lanes κ k s f n p) (lane κ k s f p) := by
  induction k generalizing P n with
  | zero =>
    rw [lanes, lane, Kernel.const_apply, Kernel.const_apply]
    exact ⟨⟨measurable_fst, by rw [Measure.map_dirac' measurable_fst]⟩, ⟨measurable_snd, by rw [Measure.map_dirac' measurable_snd]⟩⟩
  | succ k ih =>
    have L := hf.lane hb hs
    cases n with
    | zero =>
      rw [lanes_zero hb hs hf]
      exact ⟨measurePreserving_fst, measurePreserving_snd⟩
    | succ n =>
      have T := hf.turn hb hs
      have hs' : ∀ i, 0 < Fin.tail s i := fun i => hs _
      have L1 := hf.shift.lane hb hs'
      have L2 := hf.shift.lanes hb hs' n
      have A1 : IsMarkovKernel (atParent (lane κ k (Fin.tail s) (shift f)) p) := ⟨fun x => L1.isProbabilityMeasure (p, x)⟩
      have A2 : IsMarkovKernel (atParent (lanes κ k (Fin.tail s) (shift f) n) p) := ⟨fun x => L2.isProbabilityMeasure (p, x)⟩
      have h1 := lanes_cons hb hs hf n p
      have h2 := lane_cons hb hs hf p
      have g1 := skew (K := atParent (lanes κ k (Fin.tail s) (shift f) n) p) (K' := atParent (lane κ k (Fin.tail s) (shift f)) p)
        (MeasurePreserving.id (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p)) (T := Prod.fst) (fun x => (ih hs' hf.shift n (p, x)).1) measurable_fst
      have g2 := skew (K := atParent (lanes κ k (Fin.tail s) (shift f) n) p) (K' := atParent (lane κ k (Fin.tail s) (shift f)) p)
        (MeasurePreserving.id (turn κ (s 0) (value κ k (Fin.tail s) (shift f)) p)) (T := Prod.snd) (fun x => (ih hs' hf.shift n (p, x)).2) measurable_snd
      exact ⟨through h1 h2 g1 measurable_fst fun _ => rfl, through h1 h2 g2 measurable_snd fun _ => rfl⟩
end laws

variable {X P U X₁ P₁ U₁ : Type} [MeasurableSpace X] [MeasurableSpace P] [MeasurableSpace U] [MeasurableSpace X₁] [MeasurableSpace P₁] [MeasurableSpace U₁]
  {κ : Measure X} [IsProbabilityMeasure κ] {κ₁ : Measure X₁} [IsProbabilityMeasure κ₁] {σ : Measure P} [IsProbabilityMeasure σ] {σ₁ : Measure P₁} [IsProbabilityMeasure σ₁]
  {ρ : Measure U} [IsProbabilityMeasure ρ] {ρ₁ : Measure U₁} [IsProbabilityMeasure ρ₁] {b : X → ℝ} {b₁ : X₁ → ℝ} {k : ℕ} {s : Fin k → ℝ} {a : P → ℝ} {a₁ : P₁ → ℝ}
  {H : P × (Fin k → X) → U → ℝ} {H₁ : P₁ × (Fin k → X₁) → U₁ → ℝ}

section swap
variable {π : X → X₁} {u : P → P₁} {τ : U → U₁}

theorem pool_swap (hτ : MeasurePreserving τ ρ ρ₁) (l : Load b₁ a₁ H₁) {z : P × (Fin k → X)} {z₁ : P₁ × (Fin k → X₁)} (e : ∀ v, H z v = H₁ z₁ (τ v)) : pool ρ H z = pool ρ₁ H₁ z₁ := by
  have j := integral_map (μ := ρ) hτ.measurable.aemeasurable (l.at z₁).exp.aestronglyMeasurable
  rw [hτ.map_eq] at j
  simp only [pool, e, j]

theorem tilt_swap (hτ : MeasurePreserving τ ρ ρ₁) {f : U₁ → ℝ} (mf : Measurable f) : MeasurePreserving τ (ρ.tilted fun v => f (τ v)) (ρ₁.tilted f) := by
  have j := integral_map (μ := ρ) hτ.measurable.aemeasurable mf.exp.aestronglyMeasurable
  rw [hτ.map_eq] at j
  refine ⟨hτ.measurable, Measure.ext fun S hS => ?_⟩
  have m : Measurable fun v => ENNReal.ofReal (Real.exp (f v) / ∫ v, Real.exp (f v) ∂ρ₁) := (mf.exp.div_const _).ennreal_ofReal
  rw [Measure.map_apply hτ.measurable hS, Measure.tilted, Measure.tilted, withDensity_apply _ (hτ.measurable hS), withDensity_apply _ hS, ← hτ.setLIntegral_comp_preimage hS m, j]

variable (hπ : MeasurePreserving π κ κ₁) (hu : MeasurePreserving u σ σ₁) (hτ : MeasurePreserving τ ρ ρ₁) (l : Load b₁ a₁ H₁)
  (e : ∀ z v, H z v = H₁ (u z.1, fun i => π (z.2 i)) (τ v))

include hτ l e in
theorem pool_all : pool ρ H = fun z => (fun q : P × (Fin k → X₁) => pool ρ₁ H₁ (u q.1, q.2)) (z.1, fun i => π (z.2 i)) :=
  funext fun z => pool_swap hτ l (e z)

include hπ hu hτ l e in
/-- The value at the root. -/
theorem root_swap (hb₁ : Light κ₁ b₁) (hs : ∀ i, 0 < s i) (p : P) : root κ s ρ H p = root κ₁ s ρ₁ H₁ (u p) := by
  rw [root, pool_all hτ l e, value_comp hb₁ hπ k s hs ((l.tame (ρ := ρ₁)).par hu.measurable), value_par κ₁ k s (pool ρ₁ H₁) u, root]

include hπ hu hτ l e in
/-- **The mean log normalizer.** -/
theorem Bush.swap_level (c : Bush κ k s) (c₁ : Bush κ₁ k s) (hb : Light κ b) (hb₁ : Light κ₁ b₁) (hs : ∀ i, 0 < s i) (h : Load b a H) (ha : Integrable a σ) (ha₁ : Integrable a₁ σ₁) :
    ∫ ω, c.press ρ H ω ∂σ.prod c.μ - c.lift = ∫ ω, c₁.press ρ₁ H₁ ω ∂σ₁.prod c₁.μ - c₁.lift := by
  rw [(c.press_mean hb hs h ha).2, (c₁.press_mean hb₁ hs l ha₁).2, add_sub_cancel_right, add_sub_cancel_right]
  have m := (root_int (ρ := ρ₁) hb₁ hs l ha₁).aestronglyMeasurable
  rw [← hu.map_eq] at m
  have j := integral_map (μ := σ) hu.measurable.aemeasurable m
  rw [hu.map_eq] at j
  rw [j]
  exact integral_congr_ae (Eventually.of_forall fun p => root_swap hπ hu hτ l e hb₁ hs p)

include hπ hu hτ l e in
/-- **The law of two states.** -/
theorem pair_swap (hb₁ : Light κ₁ b₁) (hs : ∀ i, 0 < s i) (h : Load b a H) (d : ℕ) :
    MeasurePreserving (fun q : (P × ((Fin k → X) × (Fin k → X))) × (U × U) => (((u q.1.1, (fun i => π (q.1.2.1 i), fun i => π (q.1.2.2 i))), (τ q.2.1, τ q.2.2)) : (P₁ × ((Fin k → X₁) × (Fin k → X₁))) × (U₁ × U₁)))
      (pairLaw κ s ρ H σ d) (pairLaw κ₁ s ρ₁ H₁ σ₁ d) := by
  have t := (l.tame (ρ := ρ₁)).par hu.measurable
  have hb' := hb₁.comp hπ
  have tp : Tame (fun x => b₁ (π x)) (fun p => a₁ (u p)) (pool ρ H) := by rw [pool_all hτ l e]; exact t.comp hπ.measurable
  have K := tp.lanes hb' hs d
  have K1 := (l.tame (ρ := ρ₁)).lanes hb₁ hs d
  have D := h.duo_markov (ρ := ρ)
  have D1 := l.duo_markov (ρ := ρ₁)
  have T0 : Measurable fun z : (Fin k → X) × (Fin k → X) => ((fun i => π (z.1 i), fun i => π (z.2 i)) : (Fin k → X₁) × (Fin k → X₁)) :=
    ((all_meas hπ.measurable).comp measurable_fst).prodMk ((all_meas hπ.measurable).comp measurable_snd)
  have L (p : P) : MeasurePreserving (fun z : (Fin k → X) × (Fin k → X) => ((fun i => π (z.1 i), fun i => π (z.2 i)) : (Fin k → X₁) × (Fin k → X₁)))
      (lanes κ k s (pool ρ H) d p) (lanes κ₁ k s (pool ρ₁ H₁) d (u p)) := by
    have c := lanes_comp hb₁ hπ hs t d p
    rw [lanes_par hb₁ hs (l.tame (ρ := ρ₁)) hu.measurable, ← pool_all hτ l e] at c
    exact c
  have c1 := skew (K' := lanes κ₁ k s (pool ρ₁ H₁) d) hu L T0
  have T1 : Measurable fun v : U × U => (τ v.1, τ v.2) := (hτ.measurable.comp measurable_fst).prodMk (hτ.measurable.comp measurable_snd)
  refine skew (K := duo ρ H) (K' := duo ρ₁ H₁) c1 (T := fun v : U × U => (τ v.1, τ v.2)) (fun q => ?_) T1
  have M1 := h.markov (ρ := ρ)
  have M2 := l.markov (ρ := ρ₁)
  have w (z : P × (Fin k → X)) : MeasurePreserving τ (post ρ H z) (post ρ₁ H₁ (u z.1, fun i => π (z.2 i))) := by
    rw [post_apply h.meas, post_apply l.meas, show H z = fun v => H₁ (u z.1, fun i => π (z.2 i)) (τ v) from funext (e z)]
    exact tilt_swap hτ (l.at _)
  rw [h.duo_apply, l.duo_apply]
  exact (w (q.1, q.2.1)).prod (w (q.1, q.2.2))
end swap

/-- Averages over two leaves drawn from the masses. -/
theorem Bush.depth_draw (c : Bush κ k s) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (g : ℕ → ℝ) :
    draws c.ν c.leafLaw 2 (fun _ j => g (c.dist (j 0) (j 1))) = ∫ x, g (passed s x) ∂uniform := by
  have top (i j : c.J) : c.dist i j ≤ k := Color.Schedule.height c.shape i j
  have mp : Measurable (passed s) := (passed_mono s).measurable
  -- the law of the depth
  have law (d : ℕ) (hd : d ≤ k) : ∫ x, ((c.leafLaw x).prod (c.leafLaw x)).real {z | c.dist z.1 z.2 = d} ∂c.ν = uniform.real {x | passed s x = d} := by
    have q := c.depth_law h0 h1 hm (measurableSet_singleton (code s d))
    rw [Measure.map_apply (round_mono h0 hm).measurable (measurableSet_singleton _)] at q
    have e1 : {z : c.J × c.J | code s (c.dist z.1 z.2) ∈ ({code s d} : Set ℝ)} = {z | c.dist z.1 z.2 = d} := by
      ext z
      simp only [mem_ofPred_eq, mem_singleton_iff]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg (passed s) h
      rwa [passed_code h0 hm (top _ _), passed_code h0 hm hd] at this
    have e2 : round s ⁻¹' {code s d} = {x | passed s x = d} := by
      ext x
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, round]
      refine ⟨fun h => ?_, fun h => by rw [h]⟩
      have := congrArg (passed s) h
      rwa [passed_code h0 hm (passed_le s x), passed_code h0 hm hd] at this
    rw [e1, e2] at q
    rw [measureReal_def, ← q, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => measureReal_nonneg) (c.pair_meas _).ennreal_toReal.aestronglyMeasurable]
    congr 1
    refine lintegral_congr_ae (c.leaf_prob.mono fun x hx => ?_)
    exact ENNReal.ofReal_toReal (measure_ne_top _ _)
  have split {Z : Type} [MeasurableSpace Z] (μ : Measure Z) [IsFiniteMeasure μ] {f : Z → ℕ} (mf : ∀ d, MeasurableSet {z | f z = d}) (hf : ∀ z, f z ≤ k) :
      ∫ z, g (f z) ∂μ = ∑ d ∈ Finset.range (k + 1), g d * μ.real {z | f z = d} := by
    have e (z) : g (f z) = ∑ d ∈ Finset.range (k + 1), g d * ({z | f z = d} : Set Z).indicator 1 z := by
      rw [Finset.sum_eq_single (f z) (fun d _ hd => by rw [indicator_of_notMem (show z ∉ {y | f y = d} from fun h => hd h.symm), mul_zero]) fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le (hf z))) h,
        indicator_of_mem (show z ∈ {y | f y = f z} from rfl), Pi.one_apply, mul_one]
    simp only [e]
    have ii (d : ℕ) : Integrable (fun z => g d * ({z | f z = d} : Set Z).indicator (1 : Z → ℝ) z) μ := by
      have h1 : Integrable (({z | f z = d} : Set Z).indicator (1 : Z → ℝ)) μ := (integrable_const (1:ℝ)).indicator (mf d)
      exact h1.const_mul _
    rw [integral_finsetSum _ fun d _ => ii d]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [integral_const_mul, integral_indicator_one (mf d)]
  have s1 : ∀ᵐ y ∂c.ν, ∫ j : Fin 2 → c.J, g (c.dist (j 0) (j 1)) ∂(Measure.pi fun _ => c.leafLaw y) = ∑ d ∈ Finset.range (k + 1), g d * ((c.leafLaw y).prod (c.leafLaw y)).real {z | c.dist z.1 z.2 = d} := by
    filter_upwards [c.leaf_prob] with y hy
    have m := measurePreserving_finTwoArrow (c.leafLaw y)
    have j := integral_map (μ := Measure.pi fun _ : Fin 2 => c.leafLaw y) m.measurable.aemeasurable (f := fun z : c.J × c.J => g (c.dist z.1 z.2)) (measurable_of_countable _).aestronglyMeasurable
    rw [m.map_eq] at j
    refine j.symm.trans (split _ (fun d => (Set.to_countable _).measurableSet) fun z => top _ _)
  have i2 (d : ℕ) : Integrable (fun y => g d * ((c.leafLaw y).prod (c.leafLaw y)).real {z | c.dist z.1 z.2 = d}) c.ν := by
    have m1 : Measurable fun y => ((c.leafLaw y).prod (c.leafLaw y)).real {z | c.dist z.1 z.2 = d} := (c.pair_meas {z | c.dist z.1 z.2 = d}).ennreal_toReal
    have h1 : Integrable (fun y => ((c.leafLaw y).prod (c.leafLaw y)).real {z | c.dist z.1 z.2 = d}) c.ν := Integrable.of_bound m1.aestronglyMeasurable 1 (c.leaf_prob.mono fun y hy => by
      rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]; exact measureReal_le_one)
    exact h1.const_mul _
  rw [draws, integral_congr_ae s1, integral_finsetSum _ fun d _ => i2 d,
    split uniform (fun d => mp (measurableSet_singleton d)) fun x => passed_le s x]
  exact Finset.sum_congr rfl fun d hd => by rw [integral_const_mul, law d (Nat.lt_succ_iff.mp (Finset.mem_range.mp hd))]

/-- **Averages as integrals.** -/
theorem exists_joint {Ω S : Type} [MeasurableSpace Ω] [MeasurableSpace S] {Q : Measure Ω} [IsProbabilityMeasure Q] (K : Kernel Ω S) (hK : ∀ᵐ ω ∂Q, IsProbabilityMeasure (K ω)) (n : ℕ) :
    ∃ R : Measure (Ω × (Fin n → S)), IsProbabilityMeasure R ∧ ∀ Φ : Ω → (Fin n → S) → ℝ, Measurable (Function.uncurry Φ) → (∃ C, ∀ ω z, |Φ ω z| ≤ C) → draws Q K n Φ = ∫ p, Φ p.1 p.2 ∂R := by
  classical
  obtain ⟨ω₀, h₀⟩ := hK.exists
  let A : Set Ω := {ω | K ω univ = 1}
  have mA : MeasurableSet A := (K.measurable_coe MeasurableSet.univ) (measurableSet_singleton 1)
  let K₁ : Kernel Ω S := Kernel.piecewise mA K (Kernel.const Ω (K ω₀))
  have mk : IsMarkovKernel K₁ := ⟨fun ω => by
    by_cases h : ω ∈ A
    · rw [Kernel.piecewise_apply, if_pos h]; exact ⟨h⟩
    · rw [Kernel.piecewise_apply, if_neg h, Kernel.const_apply]; exact h₀⟩
  have md : Measurable fun (ω : Ω) (_ : Fin n) => ω := measurable_pi_lambda _ fun _ => measurable_id
  let L : Kernel Ω (Fin n → S) := (crowd K₁ n).comap (fun ω _ => ω) md
  refine ⟨Q ⊗ₘ L, inferInstance, fun Φ m ⟨C, hC⟩ => ?_⟩
  have i : Integrable (fun p : Ω × (Fin n → S) => Φ p.1 p.2) (Q ⊗ₘ L) := Integrable.of_bound m.aestronglyMeasurable C (Eventually.of_forall fun p => hC _ _)
  rw [Measure.integral_compProd i, draws]
  refine integral_congr_ae (hK.mono fun ω h => ?_)
  have hA : ω ∈ A := h.measure_univ
  have e : K₁ ω = K ω := by rw [Kernel.piecewise_apply, if_pos hA]
  change _ = ∫ z, Φ ω z ∂(Measure.pi fun _ : Fin n => K₁ ω)
  rw [e]

/-- The averages on a tree as integrals. -/
theorem Bush.exists_joint (c : Bush κ k s) (hb : Light κ b) (h : Load b a H) (n : ℕ) :
    ∃ R : Measure ((P × c.A) × (Fin n → c.J × U)), IsProbabilityMeasure R ∧ ∀ Φ : P × c.A → (Fin n → c.J × U) → ℝ, Measurable (Function.uncurry Φ) → (∃ C, ∀ ω z, |Φ ω z| ≤ C) →
      draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) n Φ = ∫ p, Φ p.1 p.2 ∂R := by
  obtain ⟨y, -, hw⟩ := c.sway (ρ := ρ) hb h σ
  have ne : NeZero (c.base ρ) := by
    obtain ⟨i⟩ : Nonempty c.J := inferInstance
    refine ⟨fun h => ?_⟩
    have e : (c.base ρ) ({i} ×ˢ univ) = 1 := by rw [Measure.prod_prod, Measure.count_singleton, measure_univ, one_mul]
    rw [h] at e
    simp at e
  have e (ω : P × c.A) : post (c.base ρ) (c.energy H) ω = (c.base ρ).tilted (c.energy H ω) := post_apply (c.energy_meas h) ω
  obtain ⟨R, pR, hR⟩ := Gibbs.exists_joint (Q := σ.prod c.μ) (post (c.base ρ) (c.energy H)) (hw.mono fun ω h => by rw [e]; exact isProbabilityMeasure_tilted h.int) n
  refine ⟨R, pR, fun Φ m hC => ?_⟩
  rw [← hR Φ m hC]
  simp only [draws, e]

/-- **Averages of functions of the common depth and of two states.** -/
theorem Bush.two_draw (c : Bush κ k s) (hb : Light κ b) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (h : Load b a H)
    {Ψ : ℕ → U × U → ℝ} (mΨ : ∀ d, Measurable (Ψ d)) {B : ℝ} (hΨ : ∀ d q, |Ψ d q| ≤ B) :
    draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) 2 (fun _ z => Ψ (c.dist (z 0).1 (z 1).1) ((z 0).2, (z 1).2)) =
      ∫ x, (∫ q, Ψ (passed s x) q.2 ∂pairLaw κ s ρ H σ (passed s x)) ∂uniform := by
  have top (i j : c.J) : c.dist i j ≤ k := Color.Schedule.height c.shape i j
  -- each depth
  have one (d : ℕ) := c.average (σ := σ) (ρ := ρ) hb h0 h (n := 2) (l := 0) (l' := 1) (by decide) (G := fun j => if c.dist (j 0) (j 1) = d then 1 else 0) (A := 1)
    (fun j => by split_ifs <;> simp) (fun π hπ j => by simp only [hπ]) (F := fun q => Ψ d q.2) ((mΨ d).comp measurable_snd) (B := B) fun q => hΨ d q.2
  have B0 : 0 ≤ B := by
    obtain ⟨v⟩ := ρ.nonempty_of_neZero
    exact (abs_nonneg _).trans (hΨ 0 (v, v))
  -- the sum over the depths
  have e {J : Type} (d : ℕ) (hd : d ≤ k) (w : ℕ → J) (f : J → ℝ) : f (w d) = ∑ i ∈ Finset.range (k + 1), (if d = i then 1 else 0) * f (w i) := by
    rw [Finset.sum_eq_single d (fun i _ hi => by rw [if_neg (Ne.symm hi), zero_mul]) fun h => absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hd)) h, if_pos rfl, one_mul]
  let I : ℕ → ℝ := fun d => ∫ q, Ψ d q.2 ∂pairLaw κ s ρ H σ d
  have g (d : ℕ) : draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) 2 (fun _ z => (if c.dist (z 0).1 (z 1).1 = d then 1 else 0) * Ψ d ((z 0).2, (z 1).2)) =
      ∫ x, (if passed s x = d then 1 else 0) * I d ∂uniform := by
    rw [one d, ← c.depth_draw h0 h1 hm fun i => (if i = d then 1 else 0) * I d]
    refine integral_congr_ae (Eventually.of_forall fun y => integral_congr_ae (Eventually.of_forall fun j => ?_))
    simp only
    split_ifs with h
    · rw [h]
    · rw [zero_mul, zero_mul]
  obtain ⟨R, pR, hR⟩ := c.exists_joint (σ := σ) (ρ := ρ) hb h 2
  have ms : Measurable fun p : (P × c.A) × (Fin 2 → c.J × U) => ((p.2 0).2, (p.2 1).2) := (((measurable_pi_apply 0).comp measurable_snd).snd).prodMk (((measurable_pi_apply 1).comp measurable_snd).snd)
  have md : Measurable fun p : (P × c.A) × (Fin 2 → c.J × U) => c.dist (p.2 0).1 (p.2 1).1 := by
    have m0 : Measurable fun p : (P × c.A) × (Fin 2 → c.J × U) => ((p.2 0).1, (p.2 1).1) := (((measurable_pi_apply 0).comp measurable_snd).fst).prodMk (((measurable_pi_apply 1).comp measurable_snd).fst)
    have m1 : Measurable fun q : c.J × c.J => c.dist q.1 q.2 := measurable_of_countable _
    exact m1.comp m0
  have m (d : ℕ) : Measurable (Function.uncurry fun (_ : P × c.A) (z : Fin 2 → c.J × U) => (if c.dist (z 0).1 (z 1).1 = d then (1:ℝ) else 0) * Ψ d ((z 0).2, (z 1).2)) :=
    (Measurable.ite (md (measurableSet_singleton d)) measurable_const measurable_const).mul ((mΨ d).comp ms)
  have bd (d : ℕ) (z : Fin 2 → c.J × U) : |(if c.dist (z 0).1 (z 1).1 = d then (1:ℝ) else 0) * Ψ d ((z 0).2, (z 1).2)| ≤ B := by
    split_ifs
    · rw [one_mul]; exact hΨ _ _
    · rw [zero_mul, abs_zero]; exact B0
  have ea : (fun (_ : P × c.A) (z : Fin 2 → c.J × U) => Ψ (c.dist (z 0).1 (z 1).1) ((z 0).2, (z 1).2)) =
      fun _ z => ∑ d ∈ Finset.range (k + 1), (if c.dist (z 0).1 (z 1).1 = d then 1 else 0) * Ψ d ((z 0).2, (z 1).2) :=
    funext fun _ => funext fun z => e (c.dist (z 0).1 (z 1).1) (top _ _) (fun d => d) fun d => Ψ d ((z 0).2, (z 1).2)
  have mp : Measurable (passed s) := (passed_mono s).measurable
  have eb (x : ℝ) : I (passed s x) = ∑ d ∈ Finset.range (k + 1), (if passed s x = d then 1 else 0) * I d := e (passed s x) (passed_le s x) (fun d => d) I
  have msum : Measurable (Function.uncurry fun (_ : P × c.A) (z : Fin 2 → c.J × U) => ∑ d ∈ Finset.range (k + 1), (if c.dist (z 0).1 (z 1).1 = d then (1:ℝ) else 0) * Ψ d ((z 0).2, (z 1).2)) := by
    have h := Finset.measurable_fun_sum (Finset.range (k + 1)) fun d _ => m d
    exact h
  have i1 (d : ℕ) : Integrable (fun p : (P × c.A) × (Fin 2 → c.J × U) => (if c.dist (p.2 0).1 (p.2 1).1 = d then (1:ℝ) else 0) * Ψ d ((p.2 0).2, (p.2 1).2)) R :=
    Integrable.of_bound (m d).aestronglyMeasurable B (Eventually.of_forall fun p => bd d p.2)
  have i2 (d : ℕ) : Integrable (fun x => (if passed s x = d then (1:ℝ) else 0) * I d) uniform :=
    Integrable.of_bound ((Measurable.ite (mp (measurableSet_singleton d)) measurable_const measurable_const).mul_const _).aestronglyMeasurable |I d| (Eventually.of_forall fun x => by
      split_ifs
      · rw [one_mul]; exact le_rfl
      · rw [zero_mul, norm_zero]; exact abs_nonneg _)
  rw [ea, hR _ msum ⟨∑ d ∈ Finset.range (k + 1), B, fun _ z => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ => bd d z)⟩,
    integral_finsetSum _ fun d _ => i1 d]
  change _ = ∫ x, I (passed s x) ∂uniform
  simp only [eb]
  rw [integral_finsetSum _ fun d _ => i2 d]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← g d, hR _ (m d) ⟨B, fun _ z => bd d z⟩]

/-- **Averages on two trees agree.** -/
theorem Bush.swap_two {π : X → X₁} {u : P → P₁} {τ : U → U₁} (hπ : MeasurePreserving π κ κ₁) (hu : MeasurePreserving u σ σ₁) (hτ : MeasurePreserving τ ρ ρ₁) (l : Load b₁ a₁ H₁)
    (e : ∀ z v, H z v = H₁ (u z.1, fun i => π (z.2 i)) (τ v)) (c : Bush κ k s) (c₁ : Bush κ₁ k s) (hb : Light κ b) (hb₁ : Light κ₁ b₁) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s)
    (h : Load b a H) {Ψ : ℕ → U₁ × U₁ → ℝ} (mΨ : ∀ d, Measurable (Ψ d)) {B : ℝ} (hΨ : ∀ d q, |Ψ d q| ≤ B) :
    draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) 2 (fun _ z => Ψ (c.dist (z 0).1 (z 1).1) (τ (z 0).2, τ (z 1).2)) =
      draws (σ₁.prod c₁.μ) (fun ω => (c₁.base ρ₁).tilted (c₁.energy H₁ ω)) 2 fun _ z => Ψ (c₁.dist (z 0).1 (z 1).1) ((z 0).2, (z 1).2) := by
  have mt : Measurable fun v : U × U => (τ v.1, τ v.2) := (hτ.measurable.comp measurable_fst).prodMk (hτ.measurable.comp measurable_snd)
  rw [c.two_draw (σ := σ) (ρ := ρ) hb h0 h1 hm h (Ψ := fun d v => Ψ d (τ v.1, τ v.2)) (fun d => (mΨ d).comp mt) (B := B) fun d q => hΨ d _,
    c₁.two_draw (σ := σ₁) (ρ := ρ₁) hb₁ h0 h1 hm l mΨ hΨ]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  have p := pair_swap hπ hu hτ l e hb₁ h0 h (passed s x)
  have mf : Measurable fun q : (P₁ × ((Fin k → X₁) × (Fin k → X₁))) × (U₁ × U₁) => Ψ (passed s x) q.2 := (mΨ _).comp measurable_snd
  have j := integral_map (μ := pairLaw κ s ρ H σ (passed s x)) p.measurable.aemeasurable mf.aestronglyMeasurable
  rw [p.map_eq] at j
  exact j.symm

/-- The law of the first of two states does not depend on the common depth. -/
theorem pair_one (hb : Light κ b) (hs : ∀ i, 0 < s i) (h : Load b a H) {φ : U → ℝ} (mφ : Measurable φ) {B : ℝ} (hφ : ∀ v, |φ v| ≤ B) :
    ∃ m : ℝ, ∀ d, ∫ q, φ q.2.1 ∂pairLaw κ s ρ H σ d = m ∧ ∫ q, φ q.2.2 ∂pairLaw κ s ρ H σ d = m := by
  have M := h.markov (ρ := ρ)
  have D := h.duo_markov (ρ := ρ)
  have L1 := (h.tame (ρ := ρ)).lane hb hs
  let g : P × (Fin k → X) → ℝ := fun q => ∫ v, φ v ∂post ρ H q
  have mg : Measurable g := by
    have : Measurable (Function.uncurry fun (_ : P × (Fin k → X)) v => φ v) := mφ.comp measurable_snd
    exact (this.stronglyMeasurable.integral_kernel_prod_right' (κ := post ρ H)).measurable
  have bg (q) : |g q| ≤ B := by
    have := norm_integral_le_of_norm_le_const (μ := post ρ H q) (f := φ) (C := B) (Eventually.of_forall hφ)
    rwa [probReal_univ, mul_one] at this
  refine ⟨∫ q, g q ∂(σ ⊗ₘ lane κ k s (pool ρ H)), fun d => ?_⟩
  have L := (h.tame (ρ := ρ)).lanes hb hs d
  have one := fun p => lanes_one hb hs (h.tame (ρ := ρ)) d p
  have s1 := skew (K' := lane κ k s (pool ρ H)) (MeasurePreserving.id σ) (T := Prod.fst) (fun p => (one p).1) measurable_fst
  have s2 := skew (K' := lane κ k s (pool ρ H)) (MeasurePreserving.id σ) (T := Prod.snd) (fun p => (one p).2) measurable_snd
  have m1 : Measurable fun q : (P × ((Fin k → X) × (Fin k → X))) × (U × U) => φ q.2.1 := mφ.comp measurable_snd.fst
  have m2 : Measurable fun q : (P × ((Fin k → X) × (Fin k → X))) × (U × U) => φ q.2.2 := mφ.comp measurable_snd.snd
  have t1 := integral_map (μ := σ ⊗ₘ lanes κ k s (pool ρ H) d) s1.measurable.aemeasurable mg.aestronglyMeasurable
  have t2 := integral_map (μ := σ ⊗ₘ lanes κ k s (pool ρ H) d) s2.measurable.aemeasurable mg.aestronglyMeasurable
  rw [s1.map_eq] at t1
  rw [s2.map_eq] at t2
  constructor
  · rw [t1, pairLaw, Measure.integral_compProd (Integrable.of_bound m1.aestronglyMeasurable B (Eventually.of_forall fun q => hφ _))]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    rw [h.duo_apply]
    exact (integral_fun_fst (μ := post ρ H (q.1, q.2.1)) (ν := post ρ H (q.1, q.2.2)) (f := φ)).trans (by rw [probReal_univ, one_smul]; rfl)
  · rw [t2, pairLaw, Measure.integral_compProd (Integrable.of_bound m2.aestronglyMeasurable B (Eventually.of_forall fun q => hφ _))]
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    simp only
    rw [h.duo_apply]
    exact (integral_fun_snd (μ := post ρ H (q.1, q.2.1)) (ν := post ρ H (q.1, q.2.2)) (f := φ)).trans (by rw [probReal_univ, one_smul]; rfl)

/-- **The common depth is independent of each state.** -/
theorem Bush.depth_free (c : Bush κ k s) (hb : Light κ b) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (h : Load b a H)
    {φ : U → ℝ} (mφ : Measurable φ) {B : ℝ} (hφ : ∀ v, |φ v| ≤ B) :
    ∃ m : ℝ, ∀ g : ℕ → ℝ, (∃ C, ∀ d, |g d| ≤ C) →
      draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) 2 (fun _ z => g (c.dist (z 0).1 (z 1).1) * φ (z 0).2) = (∫ x, g (passed s x) ∂uniform) * m ∧
      draws (σ.prod c.μ) (fun ω => (c.base ρ).tilted (c.energy H ω)) 2 (fun _ z => g (c.dist (z 0).1 (z 1).1) * φ (z 1).2) = (∫ x, g (passed s x) ∂uniform) * m := by
  obtain ⟨m, hm'⟩ := pair_one (σ := σ) (ρ := ρ) hb h0 h mφ hφ
  refine ⟨m, fun g ⟨C, hC⟩ => ?_⟩
  have C0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  have a1 := c.two_draw (σ := σ) (ρ := ρ) hb h0 h1 hm h (Ψ := fun d v => g d * φ v.1) (fun d => (mφ.comp measurable_fst).const_mul _) (B := C * B) fun d q => by
    rw [abs_mul]; exact mul_le_mul (hC d) (hφ _) (abs_nonneg _) C0
  have a2 := c.two_draw (σ := σ) (ρ := ρ) hb h0 h1 hm h (Ψ := fun d v => g d * φ v.2) (fun d => (mφ.comp measurable_snd).const_mul _) (B := C * B) fun d q => by
    rw [abs_mul]; exact mul_le_mul (hC d) (hφ _) (abs_nonneg _) C0
  constructor
  · rw [a1, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [integral_const_mul, (hm' _).1])
  · rw [a2, ← integral_mul_const]
    exact integral_congr_ae (Eventually.of_forall fun x => by simp only [integral_const_mul, (hm' _).2])
end Projection.Gibbs
#print axioms Projection.Gibbs.lanes_one
#print axioms Projection.Gibbs.Bush.swap_level
#print axioms Projection.Gibbs.Bush.depth_draw
#print axioms Projection.Gibbs.Bush.two_draw
#print axioms Projection.Gibbs.Bush.swap_two
#print axioms Projection.Gibbs.Bush.depth_free
