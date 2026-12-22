import Pursuit.Bush
import Pursuit.ColorBridge
import Pursuit.WeakEdges
/-! The common depth of two leaves drawn with the masses of the tree. Its law on the scale of the
log masses is a uniform variable rounded down to the grid. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology unitInterval
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Cascade.Color Projection.Clock Projection.Clock.Sign Projection.Observation
variable {k : ℕ} {s : Fin k → ℝ}

/-- The label of a depth: zero at the root, then the log masses. -/
def code (s : Fin k → ℝ) : ℕ → ℝ
  | 0 => 0
  | j + 1 => extend s j

/-- The number of levels passed at a time. -/
def passed (s : Fin k → ℝ) (r : ℝ) : ℕ := (Finset.univ.filter fun i => s i ≤ r).card

/-- A time rounded down to the grid. -/
def round (s : Fin k → ℝ) (r : ℝ) : ℝ := code s (passed s r)

theorem passed_le (s : Fin k → ℝ) (r : ℝ) : passed s r ≤ k := (Finset.card_filter_le _ _).trans (by simp)

theorem passed_mono (s : Fin k → ℝ) : Monotone (passed s) := fun _ _ h =>
  Finset.card_le_card fun i hi => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans h

theorem passed_iff (hm : StrictMono s) (r : ℝ) (i : Fin k) : s i ≤ r ↔ (i:ℕ) < passed s r := by
  constructor
  · intro h
    have : Finset.Iic i ⊆ Finset.univ.filter fun i => s i ≤ r := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (hm.monotone (Finset.mem_Iic.mp hj)).trans h
    have := Finset.card_le_card this
    rw [Fin.card_Iic] at this
    exact this
  · intro h
    by_contra hn
    have : (Finset.univ.filter fun i => s i ≤ r) ⊆ Finset.Iio i := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [Finset.mem_Iio]
      by_contra hij
      exact hn ((hm.monotone (not_lt.mp hij)).trans hj)
    have := Finset.card_le_card this
    rw [Fin.card_Iio] at this
    exact absurd h (not_lt.mpr this)

theorem code_mono (h0 : ∀ i, 0 < s i) (hm : StrictMono s) : MonotoneOn (code s) (Iic k) := by
  rintro (_ | i) hi (_ | j) hj h
  · exact le_rfl
  · have : j < k := hj
    simp only [code, extend, dif_pos this]; exact (h0 _).le
  · omega
  · have hj' : j < k := hj
    have hi' : i < k := hi
    simp only [code, extend, dif_pos hj', dif_pos hi']
    exact hm.monotone (Fin.mk_le_mk.mpr (Nat.le_of_succ_le_succ h))

theorem round_mono (h0 : ∀ i, 0 < s i) (hm : StrictMono s) : Monotone (round s) := fun a b h =>
  code_mono h0 hm (passed_le s a) (passed_le s b) (passed_mono s h)

theorem round_cell (h0 : ∀ i, 0 < s i) (hm : StrictMono s) {r : ℝ} (hr : 0 ≤ r) :
    (∃ j ≤ k, round s r = code s j) ∧ round s r ≤ r ∧ ∀ j ≤ k, code s j ≤ r → code s j ≤ round s r := by
  refine ⟨⟨_, passed_le s r, rfl⟩, ?_, fun j hj h => ?_⟩
  · rw [round]
    rcases hp : passed s r with _ | i
    · exact hr
    · have hi : i < k := by have := passed_le s r; omega
      simp only [code, extend, dif_pos hi]
      exact (passed_iff hm r ⟨i, hi⟩).mpr (by simp only; omega)
  · refine code_mono h0 hm hj (passed_le s r) ?_
    rcases j with _ | i
    · exact Nat.zero_le _
    · have hi : i < k := hj
      simp only [code, extend, dif_pos hi] at h
      exact (passed_iff hm r ⟨i, hi⟩).mp h

section shape
variable {B J : Type} [MeasurableSpace B] {a : Shape B J} {q : ℕ → ℝ} {n : ℕ}
theorem sched_diag (h : Schedule a n q) (i : J) : a.dist i i = n := by
  induction h with
  | tip => rfl
  | branch _ _ _ ih => simp only [Layer.tree, depth, if_true, ih]

theorem sched_symm (h : Schedule a n q) (i j : J) : a.dist i j = a.dist j i := by
  induction h with
  | tip => rfl
  | branch _ _ _ ih => simp only [Layer.tree, depth, ih i.2 j.2, eq_comm (a := i.1)]

theorem sched_ultra (h : Schedule a n q) (i j l : J) : min (a.dist i j) (a.dist i l) ≤ a.dist j l := by
  induction h with
  | tip => simp [endTree]
  | branch _ _ _ ih =>
    simp only [Layer.tree, depth]
    by_cases h1 : i.1 = j.1
    · by_cases h2 : i.1 = l.1
      · rw [if_pos h1, if_pos h2, if_pos (h1.symm.trans h2), Nat.succ_min_succ]
        exact Nat.succ_le_succ (ih _ _ _)
      · simp [h2]
    · simp [h1]
end shape

variable {X : Type} [MeasurableSpace X] {κ : Measure X}

/-- The normalized masses of the leaves. -/
def Bush.leafLaw (c : Bush κ k s) (x : c.B) : Measure c.J := Measure.count.withDensity fun i => ENNReal.ofReal (c.w i x / c.mass x)

theorem Bush.leafLaw_single (c : Bush κ k s) (x : c.B) (i : c.J) : c.leafLaw x {i} = ENNReal.ofReal (c.w i x / c.mass x) := by
  rw [leafLaw, withDensity_apply _ (measurableSet_singleton _), lintegral_singleton, Measure.count_singleton, mul_one]

/-- Pairs from a countable set. -/
theorem pair_sum {J : Type} [MeasurableSpace J] [MeasurableSingletonClass J] [Countable J] (μ : Measure J) [SFinite μ] (E : Set (J × J)) :
    (μ.prod μ) E = ∑' i, ∑' j, E.indicator 1 (i, j) * μ {j} * μ {i} := by
  have hE : MeasurableSet E := E.to_countable.measurableSet
  rw [← lintegral_indicator_one hE, lintegral_prod _ (measurable_one.indicator hE).aemeasurable, lintegral_countable']
  refine tsum_congr fun i => ?_
  rw [lintegral_countable', ENNReal.tsum_mul_right]

theorem Bush.pair_meas (c : Bush κ k s) (E : Set (c.J × c.J)) : Measurable fun x => ((c.leafLaw x).prod (c.leafLaw x)) E := by
  have (x : c.B) : SFinite (c.leafLaw x) := by unfold leafLaw; infer_instance
  simp_rw [pair_sum, c.leafLaw_single]
  have m (i : c.J) : Measurable fun x => ENNReal.ofReal (c.w i x / c.mass x) := ((c.wm i).div c.moments.meas).ennreal_ofReal
  exact Measurable.tsum fun i => Measurable.tsum fun j => ((m j).const_mul _).mul (m i)

/-- **The law of the common depth.** -/
theorem Bush.depth_law [IsProbabilityMeasure κ] (c : Bush κ k s) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) {E : Set ℝ} (hE : MeasurableSet E) :
    ∫⁻ x, ((c.leafLaw x).prod (c.leafLaw x)) {z | code s (c.dist z.1 z.2) ∈ E} ∂c.ν = uniform.map (round s) E := by
  have hf : Tame (P := Unit) (fun _ : X => 0) (fun _ => 0) (fun _ : Unit × (Fin k → X) => (0:ℝ)) :=
    ⟨measurable_const, fun _ _ => by simp⟩
  obtain ⟨d, -, h2, h3, h4, -, -, h7, h8, -⟩ := c.run (b := fun _ => 0) ⟨measurable_const, fun _ => le_rfl, fun _ => by simp⟩ hf
  let m : Model 1 :=
    { P := Unit, A := c.A, B := c.B, J := c.J, V := Unit, ν := Measure.dirac (), initial := Measure.dirac (), t := c.t, d := d, w := c.w
      f := fun _ _ => 0, grown := h8 fun _ => rfl }
  have hd := sched_diag c.shape
  have ht := Schedule.height c.shape
  simp only at hd ht
  let g : Grid m (round s) :=
    { mono := round_mono h0 hm
      depth := c.dist
      legal := by
        obtain ⟨F, e1, e2, e3⟩ := h7
        refine ⟨F, e1, e2, fun z hz => ?_⟩
        obtain ⟨π, y⟩ := e3 z hz
        exact ⟨π, y.level, fun _ _ => rfl, y.score, y.weight⟩
      code := code s
      diag := fun i => by
        rw [hd, round, passed, Finset.filter_true_of_mem fun i _ => (h1 i).le]
        simp
      symm := fun i j => by have := sched_symm c.shape i j; simp only at this; rw [this]
      ultr := fun i j l => by
        have := sched_ultra c.shape i j l
        simp only at this
        rw [← (code_mono h0 hm).map_min (ht i j) (ht i l)]
        exact code_mono h0 hm (min_le_of_left_le (ht i j)) (ht j l) this }
  have L : Grid.Left g k :=
    { shape := by
        change Schedule (⟨c.t, d.bare, c.w, d.mass, c.dist⟩ : Shape c.B c.J) k (extend s)
        rw [h2, h4]; exact c.shape
      zero := rfl
      order := code_mono h0 hm
      cell := fun r hr => round_cell h0 hm hr.1 }
  have : IsProbabilityMeasure (uniform.map (round s)) := Measure.isProbabilityMeasure_map (round_mono h0 hm).measurable.aemeasurable
  have G := Tree.marked_gg (Grid.marking L.correct)
  have e := G.edges 0 1 (by decide)
  set S : Set (c.J × c.J) := {z | code s (c.dist z.1 z.2) ∈ E} with hS
  have mS : MeasurableSet S := S.to_countable.measurableSet
  have pm : Measurable (Function.uncurry m.draw.pick) := m.draw.meas
  have ev : MeasurableSet {w : c.B × Seeds | (m.draw.pick w.1 (w.2 0), m.draw.pick w.1 (w.2 1)) ∈ S} :=
    ((pm.comp (measurable_fst.prodMk ((measurable_pi_apply 0).comp measurable_snd))).prodMk
      (pm.comp (measurable_fst.prodMk ((measurable_pi_apply 1).comp measurable_snd)))) mS
  rw [← e.map_eq, Measure.map_apply e.measurable hE]
  change _ = (d.bare.prod iid) {w : c.B × Seeds | (m.draw.pick w.1 (w.2 0), m.draw.pick w.1 (w.2 1)) ∈ S}
  have hl := m.draw.law
  change ∀ᵐ x ∂d.bare, ∀ i, (Measure.map (m.draw.pick x) volume).real {i} = c.w i x / d.mass x at hl
  have hp := c.moments.pos
  generalize m.draw.pick = pk at hl pm ev ⊢
  rw [h2, h4] at hl
  rw [h2, Measure.prod_apply ev]
  refine lintegral_congr_ae ?_
  filter_upwards [hl, hp] with x hx px
  have mx : Measurable (pk x) := pm.comp measurable_prodMk_left
  have : IsProbabilityMeasure (Measure.map (pk x) (volume : Measure I)) := Measure.isProbabilityMeasure_map mx.aemeasurable
  have law : Measure.map (pk x) (volume : Measure I) = c.leafLaw x := by
    refine Measure.ext_of_singleton fun i => ?_
    rw [c.leafLaw_single, ← hx i, ofReal_measureReal]
  have two : MeasurePreserving (fun z : Seeds => (z 0, z 1)) iid ((volume : Measure I).prod volume) :=
    (measurePreserving_finTwoArrow (volume : Measure I)).comp (take_law 2)
  have t := ((MeasurePreserving.mk mx rfl : MeasurePreserving (pk x) volume _).prod (MeasurePreserving.mk mx rfl : MeasurePreserving (pk x) volume _)).comp two
  rw [← law, ← t.map_eq, Measure.map_apply t.measurable mS]
  rfl
end Projection.Gibbs
#print axioms Projection.Gibbs.Bush.depth_law
