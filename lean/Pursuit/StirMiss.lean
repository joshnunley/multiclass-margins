import Pursuit.StirProbe
import Pursuit.Drawn
import Pursuit.Gram
/-! **The error of one perturbation**, as a function of all amplitudes, and the array of overlaps of
a finite system. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Clock Projection.Clock.Bulk Projection.Clock.Sign

section meas
variable {A Ω T : Type} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace T] {P : Measure Ω} [SFinite P] {G : Measure T} [SigmaFinite G]

/-- The mean distance of a linear term from its mean depends measurably on parameters. -/
theorem drift_meas {H : A → Ω → T → ℝ} (hH : Measurable fun q : (A × Ω) × T => H q.1.1 q.1.2 q.2) {g : Ω → T → ℝ} (hg : Measurable (Function.uncurry g))
    {y : A → ℝ} (hy : Measurable y) : Measurable fun a => drift P G (H a) g (y a) := by
  have e : Measurable (Function.uncurry fun (q : A × Ω) z => H q.1 q.2 z + y q.1 * g q.2 z) :=
    hH.add ((hy.comp measurable_fst.fst).mul (hg.comp (measurable_fst.snd.prodMk measurable_snd)))
  have m : Measurable fun q : A × Ω => mean G (H q.1 q.2) (g q.2) (y q.1) :=
    tilt_meas (A := A × Ω) (E := fun q z => H q.1 q.2 z + y q.1 * g q.2 z) (f := fun q z => g q.2 z) e (hg.comp (measurable_fst.snd.prodMk measurable_snd))
  have M : Measurable fun a => ∫ ω, mean G (H a ω) (g ω) (y a) ∂P := (StronglyMeasurable.integral_prod_right (f := fun a ω => mean G (H a ω) (g ω) (y a)) (ν := P) m.stronglyMeasurable).measurable
  have zm : Measurable fun q : A × Ω => ∫ z, Real.exp (H q.1 q.2 z + y q.1 * g q.2 z) ∂G := (e.exp.stronglyMeasurable.integral_prod_right (ν := G)).measurable
  have k : Measurable fun q : (A × Ω) × T => ENNReal.ofReal (Real.exp (H q.1.1 q.1.2 q.2 + y q.1.1 * g q.1.2 q.2) / ∫ z, Real.exp (H q.1.1 q.1.2 z + y q.1.1 * g q.1.2 z) ∂G) *
      ENNReal.ofReal |g q.1.2 q.2 - ∫ ω, mean G (H q.1.1 ω) (g ω) (y q.1.1) ∂P| :=
    (e.exp.div (zm.comp measurable_fst)).ennreal_ofReal.mul (((hg.comp (measurable_fst.snd.prodMk measurable_snd)).sub (M.comp measurable_fst.fst)).abs.ennreal_ofReal)
  have r (a : A) : drift P G (H a) g (y a) = ∫⁻ ω, ∫⁻ z, ENNReal.ofReal (Real.exp (H a ω z + y a * g ω z) / ∫ z, Real.exp (H a ω z + y a * g ω z) ∂G) *
      ENNReal.ofReal |g ω z - ∫ ω, mean G (H a ω) (g ω) (y a) ∂P| ∂G ∂P := by
    refine lintegral_congr fun ω => ?_
    rw [law, lintegral_tilted]
  simp_rw [r]
  exact Measurable.lintegral_prod_right' (f := fun q : A × Ω => ∫⁻ z, ENNReal.ofReal (Real.exp (H q.1 q.2 z + y q.1 * g q.2 z) / ∫ z, Real.exp (H q.1 q.2 z + y q.1 * g q.2 z) ∂G) *
      ENNReal.ofReal |g q.2 z - ∫ ω, mean G (H q.1 ω) (g ω) (y q.1) ∂P| ∂G) (k.lintegral_prod_right')
end meas

/-- Exchanging equal classes gives a positive table. -/
theorem class_pos {r : ℕ → ℕ → Prop} [∀ i j, Decidable (r i j)] (h : Equivalence r) : Pos fun i j => if r i j then 1 else 0 := by
  classical
  intro n x
  have ex (i : ℕ) : ∃ j, r i j := ⟨i, h.refl i⟩
  let c : ℕ → ℕ := fun i => Nat.find (ex i)
  have cs (i : ℕ) : r i (c i) := Nat.find_spec (ex i)
  have e (i j : ℕ) : r i j ↔ c i = c j := by
    constructor
    · intro hij
      have : (fun l => r i l) = fun l => r j l := funext fun l => propext ⟨fun a => h.trans (h.symm hij) a, fun a => h.trans hij a⟩
      exact le_antisymm (Nat.find_min' (ex i) (h.trans hij (cs j))) (Nat.find_min' (ex j) (h.trans (h.symm hij) (cs i)))
    · intro hc
      have a := cs i
      rw [hc] at a
      exact h.trans a (h.symm (cs j))
  have b (i : ℕ) (hi : i ∈ Finset.range n) : c i ∈ Finset.range n :=
    Finset.mem_range.mpr ((Nat.find_min' (ex i) (h.refl i)).trans_lt (Finset.mem_range.mp hi))
  have s : ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, x i * x j * (if r i j then 1 else 0) =
      ∑ l ∈ Finset.range n, (∑ i ∈ Finset.range n, if c i = l then x i else 0) ^ 2 := by
    have t (l : ℕ) : (∑ i ∈ Finset.range n, if c i = l then x i else 0) ^ 2 = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, (if c i = l then x i else 0) * (if c j = l then x j else 0) := by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [t]
    refine Eq.symm (Finset.sum_comm.trans (Finset.sum_congr rfl fun i hi => Finset.sum_comm.trans (Finset.sum_congr rfl fun j _ => ?_)))
    rw [Finset.sum_eq_single_of_mem (c i) (b i hi) fun l _ hl => by rw [if_neg hl.symm, zero_mul], if_pos rfl]
    simp only [e]
    by_cases hc : c i = c j
    · rw [if_pos hc, if_pos hc.symm, mul_one]
    · rw [if_neg hc, if_neg (Ne.symm hc), mul_zero, mul_zero]
  rw [s]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

section tree
variable {X : Type} [MeasurableSpace X] {κ : Measure X} {k : ℕ} {s : Fin k → ℝ}

/-- **The labels of the common depths form a positive table**, also after one is put on the diagonal. -/
theorem Bush.label_pos (c : Bush κ k s) (h0 : ∀ i, 0 < s i) (h1 : ∀ i, s i < 1) (hm : StrictMono s) (l : ℕ → c.J) :
    Pos fun i j => if i = j then 1 else code s (c.dist (l i) (l j)) := by
  have hd := sched_diag c.shape
  have hs := sched_symm c.shape
  have hu := sched_ultra c.shape
  have ht := Color.Schedule.height c.shape
  simp only at hd hs hu ht
  have cm := code_mono h0 hm
  have steps (d : ℕ) (hdk : d ≤ k) : code s d = ∑ m ∈ Finset.range k, if m + 1 ≤ d then code s (m + 1) - code s m else 0 := by
    rw [← Finset.sum_filter, show (Finset.range k).filter (fun m => m + 1 ≤ d) = Finset.range d by ext m; simp; omega, Finset.sum_range_sub]
    simp [code]
  have cl (m : ℕ) (hmk : m + 1 ≤ k) : Pos fun i j => if m + 1 ≤ c.dist (l i) (l j) then (1:ℝ) else 0 := by
    refine class_pos (r := fun i j => m + 1 ≤ c.dist (l i) (l j)) ⟨fun i => by rw [hd]; exact hmk, fun {i j} h => by rw [hs]; exact h, fun {i j q} h h' => ?_⟩
    have := hu (l j) (l i) (l q)
    rw [hs (l j) (l i)] at this
    exact (le_min h h').trans this
  have body : Pos fun i j => code s (c.dist (l i) (l j)) := by
    have := Pos.sum (Finset.range k) (y := fun m i j => (code s (m + 1) - code s m) * if m + 1 ≤ c.dist (l i) (l j) then 1 else 0) fun m hmk => by
      have := Finset.mem_range.mp hmk
      exact (cl m this).scale (sub_nonneg.mpr (cm (by simp only [mem_Iic]; omega) (by simpa using this) (Nat.le_succ m)))
    convert this using 3 with i j
    rw [steps _ (ht _ _)]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  have kk : code s k ≤ 1 := by
    rcases k with _ | k
    · simp [code]
    · simp only [code, extend, dif_pos (Nat.lt_succ_self k)]; exact (h1 _).le
  have diag := (class_pos (r := fun i j : ℕ => i = j) ⟨fun _ => rfl, fun h => h.symm, fun h h' => h.trans h'⟩).scale (sub_nonneg.mpr kk)
  have := body.add diag
  convert this using 3 with i j
  by_cases h : i = j
  · subst h; simp [hd]
  · simp [h]
end tree
end Projection.Gibbs
#print axioms Projection.Gibbs.drift_meas
#print axioms Projection.Gibbs.Bush.label_pos
