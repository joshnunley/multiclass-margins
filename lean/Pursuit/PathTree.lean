import Pursuit.StepMatch
import Pursuit.PriceCost
/-! **A step path of the paper as a path on a tree.** -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Pressure Projection.Clock.Bulk
variable {r : ℕ} (p : Law.Path r)

theorem inc_nonneg (j) : 0 ≤ p.inc j := nonneg_iff_posSemidef.mpr (p.inc_psd j)

theorem at_mono : Monotone p.at' := fun t u h => by
  rw [← sub_nonneg, at_sub p h]
  exact Finset.sum_nonneg fun j _ => by split_ifs; exacts [inc_nonneg p j, le_rfl]

theorem at_pos (x : ℝ) : 0 ≤ p.at' x := Finset.sum_nonneg fun j _ => by split_ifs; exacts [inc_nonneg p j, le_rfl]

theorem at_cap (x : ℝ) : p.at' x ≤ 1 := by
  have a : p.at' x ≤ p.q (Fin.last p.l) := by
    rw [← p.sum_inc]
    exact Finset.sum_le_sum fun j _ => by split_ifs; exacts [le_rfl, inc_nonneg p j]
  exact a.trans (sub_nonneg.mp (nonneg_iff_posSemidef.mpr p.last.posSemidef))

/-- The jump times after zero. -/
def turns : Fin p.l → ℝ := fun j => p.s j.succ

theorem turns_pos (j) : 0 < turns p j := by rw [← p.start]; exact p.increasing (Fin.succ_pos j)

theorem turns_code (d : ℕ) (hd : d ≤ p.l) : code (turns p) d = p.s ⟨d, Nat.lt_succ_of_le hd⟩ := by
  rcases d with _ | d
  · exact p.start.symm
  · exact code_succ (s := turns p) ⟨d, hd⟩

/-- **The path is constant between its jumps.** -/
theorem path_fits : Fits (turns p) p.at' where
  h0 := turns_pos p
  h1 j := p.below _
  hm i j h := p.increasing (Fin.succ_lt_succ_iff.mpr h)
  eq x hx := by
    have hm : StrictMono (turns p) := fun i j h => p.increasing (Fin.succ_lt_succ_iff.mpr h)
    obtain ⟨-, h2, h3⟩ := round_cell (turns_pos p) hm hx.1
    rw [Law.Path.at', Law.Path.at']
    refine Finset.sum_congr rfl fun j _ => if_congr ⟨fun q => ?_, fun q => q.trans h2⟩ rfl rfl
    have c := turns_code p j (Nat.lt_succ_iff.mp j.2)
    rw [← c] at q ⊢
    exact h3 j (Nat.lt_succ_iff.mp j.2) q

theorem path_path : Path p.at' := by
  have m : StronglyMeasurable p.at' := by
    refine Finset.stronglyMeasurable_fun_sum _ fun j _ => ?_
    exact StronglyMeasurable.ite measurableSet_Ici stronglyMeasurable_const stronglyMeasurable_const
  refine ⟨m, ∑ j, ‖p.inc j‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun x _ => (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)⟩
  split_ifs
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem path_right : Right p.at' := (path_fits p).right

theorem path_top : (1 - p.at' (code (turns p) p.l)).PosDef := by
  have e : p.at' (code (turns p) p.l) = p.q (Fin.last p.l) := at_last p fun j => by
    rw [turns_code p _ le_rfl]; exact p.increasing.monotone (Fin.le_last j)
  rw [e]; exact p.last

/-- The two forms of the resolvent matrices. -/
theorem path_res {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : Ordered.C p.at' t = p.C t := by
  have i : Integrable p.at' (volume.restrict (Ioc t 1)) := by
    have := Projection.Ordered.Path.int (path_path p)
    exact this.mono_set (Ioc_subset_Ioc_left ht.1)
  have e : tail p.at' t = Matrix.of fun a b => ∫ v in t..1, p.at' v a b := by
    ext a b
    rw [Matrix.of_apply, intervalIntegral.integral_of_le ht.2, tail]
    let L : Matrix (Fin r) (Fin r) ℝ →L[ℝ] ℝ := LinearMap.toContinuousLinearMap ((LinearMap.proj b : (Fin r → ℝ) →ₗ[ℝ] ℝ) ∘ₗ (LinearMap.proj a : (Fin r → Fin r → ℝ) →ₗ[ℝ] (Fin r → ℝ)))
    exact (L.integral_comp_comm i).symm
  rw [Ordered.C, Law.Path.C, e]; abel

/-- **The cost of the path.** -/
theorem path_spin : Direct.spin p.at' = p.A := by
  have h0 : Ordered.C p.at' 0 = p.C 0 := path_res p ⟨le_rfl, zero_le_one⟩
  rw [Direct.spin, Law.Path.A, h0, at_zero, intervalIntegral.integral_of_le zero_le_one]
  congr 2
  refine setIntegral_congr_fun measurableSet_Ioc fun t ht => ?_
  rw [path_res p ⟨ht.1.le, ht.2⟩]
end Projection.Gibbs
#print axioms Projection.Gibbs.path_fits
#print axioms Projection.Gibbs.path_spin
