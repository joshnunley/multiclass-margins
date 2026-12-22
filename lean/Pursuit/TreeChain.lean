import Pursuit.RungPush
import Pursuit.LinearGaussian
import Pursuit.Cooled
/-! **The mean contribution of a row as a recursion with Gaussian increments.** -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped ENNReal Topology MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade
open Projection.Law (Ev Mt gau chain lm Steps)
variable {r : ℕ}

/-- A matrix applied to independent standard Gaussian variables. -/
theorem shoot (B : Mt r) : MeasurePreserving (fun x : Fin r → ℝ => (toLp 2 (B *ᵥ x) : Ev r)) (gauss (Fin r)) (gau (B * Bᵀ)) := by
  have a : MeasurePreserving (fun x : Fin r → ℝ => (toLp 2 x : Ev r)) (gauss (Fin r)) (stdGaussian (Ev r)) := ⟨by fun_prop, map_pi_eq_stdGaussian⟩
  exact (Projection.Replica.gaussian_linear B rfl).comp a

theorem up_lm {X : Type} [MeasurableSpace X] {κ : Measure X} {m : ℝ} (hm : m ≠ 0) (u : X → ℝ) : up m κ u = lm m κ u := by
  rw [lm, if_neg hm, up, Z, div_eq_inv_mul]

/-- The steps of a tree below its root. -/
def rungs {k : ℕ} (s : Fin k → ℝ) (B : Fin k → Mt r) : Steps r := List.ofFn fun i => (s i, gau (B i * (B i)ᵀ))

theorem rungs_good {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (B : Fin k → Mt r) : Law.Good (rungs s B) := by
  intro t ht
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp ht
  exact ⟨(hs i).le, inferInstance⟩

/-- **The recursion on the tree.** -/
theorem value_chain {L b : ℝ} : ∀ (k : ℕ) (s : Fin k → ℝ) (_ : ∀ i, 0 < s i) (B : Fin k → Mt r) {P : Type} (x : P → Ev r) {f : P → Ev r → ℝ} (_ : ∀ p, Law.Tame L b (f p)) (p : P),
    value (gauss (Fin r)) k s (fun z => f z.1 (x z.1 + ∑ i, toLp 2 (B i *ᵥ z.2 i))) p = chain (rungs s B) (f p) (x p) := by
  intro k
  induction k with
  | zero => intro s _ B P x f _ p; simp [value, rungs, chain]
  | succ k ih =>
    intro s hs B P x f hf p
    have g : Law.Good (rungs (Fin.tail s) (Fin.tail B)) := rungs_good (fun i => hs _) _
    have e (y : Fin r → ℝ) : value (gauss (Fin r)) k (Fin.tail s) (shift fun z : P × (Fin (k + 1) → Fin r → ℝ) => f z.1 (x z.1 + ∑ i, toLp 2 (B i *ᵥ z.2 i))) (p, y) =
        chain (rungs (Fin.tail s) (Fin.tail B)) (f p) (x p + toLp 2 (B 0 *ᵥ y)) := by
      rw [← ih (Fin.tail s) (fun i => hs _) (Fin.tail B) (P := P × (Fin r → ℝ)) (fun q => x q.1 + toLp 2 (B 0 *ᵥ q.2)) (f := fun q => f q.1) (fun q => hf q.1) (p, y)]
      congr 1
      funext z
      simp only [shift, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, add_assoc]
      rfl
    have mc : Measurable fun g : Ev r => chain (rungs (Fin.tail s) (Fin.tail B)) (f p) (x p + g) := (Law.chain_tame (hf p) g).continuous.measurable.comp (measurable_const_add (x p))
    simp only [value, e]
    rw [up_comp (shoot (B 0)) (s 0) mc, up_lm (hs 0).ne']
    have c : rungs s B = (s 0, gau (B 0 * (B 0)ᵀ)) :: rungs (Fin.tail s) (Fin.tail B) := List.ofFn_succ
    rw [c, chain]

/-- A potential as a test on the Euclidean space. -/
theorem Pot.tame {Y : Type} [MeasurableSpace Y] (h : Pot Y (Fin r)) (y : Y) : Law.Tame (r * h.L) h.b fun v : Ev r => h.f y v.ofLp where
  lip v w := by
    have a := h.lip y (x := v.ofLp) (x' := w.ofLp) (δ := ‖v - w‖) (fun α => by simpa using PiLp.norm_apply_le (v - w) α) (norm_nonneg _)
    rw [Fintype.card_fin] at a
    linarith [(abs_le.mp a).2]
  bdd v := h.f_le _ _

/-- All steps of a tree, with the root as a step of mass zero. -/
def treeSteps {k : ℕ} (s : Fin k → ℝ) (B : Fin (k + 1) → Mt r) : Steps r := (0, gau (B 0 * (B 0)ᵀ)) :: rungs s fun i => B i.succ

theorem treeSteps_good {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (B : Fin (k + 1) → Mt r) : Law.Good (treeSteps s B) := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | h
  · exact ⟨le_rfl, inferInstance⟩
  · exact rungs_good hs _ t h

/-- **The mean value of a potential on the tree.** -/
theorem cell_chain {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] {k : ℕ} {s : Fin k → ℝ} (hs : ∀ i, 0 < s i) (h : Pot Y (Fin r)) (B : Fin (k + 1) → Mt r) :
    cellOf ν s h (fun α l β => B l α β) = ∫ y, chain (treeSteps s B) (fun v : Ev r => h.f y v.ofLp) 0 ∂ν := by
  have dr (x : Fin r → ℝ) (z : Fin k → Fin r → ℝ) : drive (fun α l β => B l α β) x z = (toLp 2 (B 0 *ᵥ x) + ∑ i, toLp 2 (B i.succ *ᵥ z i) : Ev r).ofLp := by
    funext α
    simp only [drive, pair, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, ofLp_add, ofLp_sum, Pi.add_apply, Finset.sum_apply]
    rfl
  have v (p : Y × (Fin r → ℝ)) : value (gauss (Fin r)) k s (slab h fun α l β => B l α β) p = chain (rungs s fun i => B i.succ) (fun v : Ev r => h.f p.1 v.ofLp) (toLp 2 (B 0 *ᵥ p.2)) := by
    rw [← value_chain k s hs (fun i => B i.succ) (P := Y × (Fin r → ℝ)) (fun q => toLp 2 (B 0 *ᵥ q.2)) (f := fun q v => h.f q.1 v.ofLp) (fun q => h.tame q.1) p]
    congr 1
    funext z
    rw [slab, dr]
  have hb := mass1_light (ι := Fin r) (le_refl (0:ℝ))
  obtain ⟨c, hc⟩ := value_ok hb k s hs
  have T := slab_tame h fun α l β => B l α β
  obtain ⟨m, e⟩ := hc T
  have i : Integrable (value (gauss (Fin r)) k s (slab h fun α l β => B l α β)) (ν.prod (gauss (Fin r))) := Integrable.of_bound m.aestronglyMeasurable (h.b + c) (Eventually.of_forall e)
  rw [cellOf, integral_prod _ i]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [v]
  have g : Law.Good (rungs s fun i => B i.succ) := rungs_good hs _
  have mc : Measurable (chain (rungs s fun i => B i.succ) fun v : Ev r => h.f y v.ofLp) := (Law.chain_tame (h.tame y) g).continuous.measurable
  have sh := shoot (B 0)
  have j := integral_map (μ := gauss (Fin r)) sh.measurable.aemeasurable mc.aestronglyMeasurable
  rw [sh.map_eq] at j
  rw [← j]
  change _ = lm 0 _ _
  rw [lm, if_pos rfl]
  simp only [zero_add]
end Projection.Gibbs
#print axioms Projection.Gibbs.value_chain
#print axioms Projection.Gibbs.cell_chain
