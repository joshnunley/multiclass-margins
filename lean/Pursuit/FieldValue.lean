import Pursuit.QuadTree
import Pursuit.TreeSum
import Pursuit.Sway
import Pursuit.Rung
import Pursuit.SceneTurn
/-! **The value of a linear field on a tree.** -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Pressure Projection.Pressure.Direct
variable {r : Type} [Fintype r] [DecidableEq r] {k N : ℕ}

theorem trace_frm {n : Type} [Fintype n] (D : Mat r) (w : Matrix n r ℝ) : (wᵀ * w * D).trace = frm D w := by
  rw [trace_mul_comm]
  simp only [frm, trace, diag_apply, mul_apply, transpose_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  have e (y : r) : ∑ x : r, ∑ i, D x y * (w i y * w i x) = ∑ i, ∑ x, D x y * (w i y * w i x) := Finset.sum_comm
  simp only [e]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j _ => by ring

/-- The direction of the linear field in its own marks. -/
def beam (A : Fin (k + 1) → Mat r) (u : St N r) : Coef (Fin N × r) k := fun l q => √N * (fr u * A l) q.1 q.2

/-- The matrix of the field at a branch. -/
def mixed (A : Fin (k + 1) → Mat r) (y : Fin N × r → ℝ) (x : Fin k → (Fin N × r → ℝ)) : Matrix (Fin N) r ℝ := fun i => A 0 *ᵥ line y i + ∑ j, A j.succ *ᵥ line (x j) i

theorem beam_pair (A : Fin (k + 1) → Mat r) (u : St N r) (y : Fin N × r → ℝ) (x : Fin k → (Fin N × r → ℝ)) :
    pair (beam A u) (Fin.cons y x) = √N * ((mixed A y x)ᵀ * fr u).trace := by
  have one (B : Mat r) (z : Fin N × r → ℝ) : ∑ q : Fin N × r, √N * (fr u * B) q.1 q.2 * z q = √N * ∑ a, ∑ γ, (B *ᵥ line z a) γ * fr u a γ := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [mul_apply, mulVec, dotProduct, line, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun β _ => by ring
  have t : ((mixed A y x)ᵀ * fr u).trace = ∑ a, ∑ γ, mixed A y x a γ * fr u a γ := by
    simp only [trace, diag_apply, mul_apply, transpose_apply]
    exact Finset.sum_comm
  rw [t]
  simp only [pair, beam, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, one, mixed, Pi.add_apply, Finset.sum_apply, add_mul, Finset.sum_mul, Finset.sum_add_distrib, mul_add]
  congr 1
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_comm

variable [MeasurableSpace (Matrix (Fin N) r ℝ)] [BorelSpace (Matrix (Fin N) r ℝ)]

theorem beam_load (A : Fin (k + 1) → Mat r) : ∃ K : ℝ, 0 ≤ K ∧ Load (fun x : Fin N × r → ℝ => K * mass1 x) (fun y : Fin N × r → ℝ => K * mass1 y) fun z (u : St N r) => pair (beam A u) (Fin.cons z.1 z.2) := by
  let c : ℝ := ∑ l, ∑ γ, ∑ β, |A l γ β|
  have c0 : 0 ≤ c := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have ent (u : St N r) (l : Fin (k + 1)) (q : Fin N × r) : |beam A u l q| ≤ √N * c := by
    rw [beam, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_apply]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans ?_) (Real.sqrt_nonneg _)
    have one (γ : r) : |fr u q.1 γ * A l γ q.2| ≤ ∑ β, |A l γ β| := by
      rw [abs_mul]
      have a : |fr u q.1 γ| ≤ 1 := (entry_le _ _ _).trans (Plain.fr_norm u)
      exact (mul_le_of_le_one_left (abs_nonneg _) a).trans (Finset.single_le_sum (f := fun β => |A l γ β|) (fun _ _ => abs_nonneg _) (Finset.mem_univ _))
    refine (Finset.sum_le_sum fun γ _ => one γ).trans ?_
    exact Finset.single_le_sum (f := fun l => ∑ γ, ∑ β, |A l γ β|) (fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ l)
  refine ⟨√N * c, mul_nonneg (Real.sqrt_nonneg _) c0, ⟨?_, fun y x u => ?_⟩⟩
  · have mT : Measurable (beam (N := N) A) := by
      refine measurable_pi_lambda _ fun l => measurable_pi_lambda _ fun q => ?_
      simp only [beam, mul_apply]
      exact (Finset.measurable_fun_sum _ fun γ _ => (fr_meas _ _).mul_const _).const_mul _
    have a := (pair_form (U := St N r) (t := beam A) mT).comp ((cons_meas.comp measurable_fst).prodMk measurable_snd : Measurable fun q : ((Fin N × r → ℝ) × (Fin k → (Fin N × r → ℝ))) × St N r => ((Fin.cons q.1.1 q.1.2 : Coef (Fin N × r) k), q.2))
    exact a
  · refine (pair_bound (ent u) _).trans (le_of_eq ?_)
    rw [Fin.sum_univ_succ, Fin.cons_zero, mul_add]
    simp only [Fin.cons_succ]
    exact congrArg _ (Finset.mul_sum _ _ _)

variable [SecondCountableTopology (Matrix (Fin N) r ℝ)] [MeasurableSpace (Mat r)] [BorelSpace (Mat r)] [SecondCountableTopology (Mat r)]

/-- **The mean value of the field.** -/
theorem beam_mean (hN : 0 < N) {ρ : Measure (St N r)} [IsProbabilityMeasure ρ] (inv : Rotation.Invariant (ρ.map fr)) {s : Fin k → ℝ} (hs : ∀ i, 0 < s i)
    (A : Fin (k + 1) → Mat r) {D : Fin (k + 1) → Mat r} (h0 : (D 0).PosDef) (st : ∀ i : Fin k, D i.succ = D i.castSucc + s i • (A i.succ * (A i.succ)ᵀ))
    {b : Mat r} (hb : b.PosDef) {δ : ℝ} (δ0 : 0 < δ) (δ1 : δ < 1) (top : (D (Fin.last k))⁻¹ = b⁻¹ + δ • (1 : Mat r)) (hp : 0 < (gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) :
    ∫ y, root (gauss (Fin N × r)) s ρ (fun z (u : St N r) => pair (beam A u) (Fin.cons z.1 z.2)) y ∂gauss (Fin N × r) ≤
      N * ((b - 1).trace / 2 - Real.log b.det / 2 + δ * (3 + ((b - 1)ᵀ * (b - 1)).trace) / 4 + (∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i) / 2 + ((D 0)⁻¹ * (A 0 * (A 0)ᵀ)).trace / 2) -
        Real.log ((gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) := by
  obtain ⟨K, K0, ld⟩ := beam_load (N := N) A
  have li := mass1_light (ι := Fin N × r) K0
  set c : ℝ := N * ((b - 1).trace / 2 - Real.log b.det / 2 + δ * (3 + ((b - 1)ᵀ * (b - 1)).trace) / 4) - Real.log ((gauss (Fin N × r)).real {G | gram G ∈ tight N δ}) with hc
  set e : ℝ := ∑ i : Fin k, (Real.log (D i.succ).det - Real.log (D i.castSucc).det) / s i with he
  have q (y : Fin N × r → ℝ) := value_quad_le li k s hs D (fun i => A i.succ) h0 st (ld.tame (ρ := ρ)) (fun y i => A 0 *ᵥ line y i) c (fun y x => by
    have f := field_le hN hb δ0 δ1 inv (mixed A y x) hp
    rw [trace_frm, ← top] at f
    change Real.log (∫ u, Real.exp (pair (beam A u) (Fin.cons y x)) ∂ρ) ≤ _
    simp only [beam_pair]
    refine f.trans (le_of_eq ?_)
    rw [hc]
    have : frm (D (Fin.last k))⁻¹ (mixed A y x) = frm (D (Fin.last k))⁻¹ fun i => A 0 *ᵥ line y i + ∑ j, A j.succ *ᵥ line (x j) i := rfl
    rw [this]; ring) y
  obtain ⟨C, hC⟩ := value_ok li k s hs
  obtain ⟨m, g⟩ := hC (ld.tame (ρ := ρ))
  have ir : Integrable (root (gauss (Fin N × r)) s ρ fun z (u : St N r) => pair (beam A u) (Fin.cons z.1 z.2)) (gauss (Fin N × r)) :=
    ((mass1_int.const_mul K).add (integrable_const C)).mono' m.aestronglyMeasurable (Eventually.of_forall g)
  obtain ⟨i1, v1⟩ := frm_mean (n := Fin N) (D 0)⁻¹ (A 0)
  have i2 : Integrable (fun y : Fin N × r → ℝ => c + Fintype.card (Fin N) / 2 * e + frm (D 0)⁻¹ (fun i => A 0 *ᵥ line y i) / 2) (gauss (Fin N × r)) := (integrable_const _).add (i1.div_const 2)
  refine (integral_mono ir i2 q).trans (le_of_eq ?_)
  rw [integral_add (integrable_const _) (i1.div_const 2), integral_const, probReal_univ, one_smul, integral_div, v1, Fintype.card_fin, hc]
  ring
end Projection.Gibbs
#print axioms Projection.Gibbs.beam_mean
