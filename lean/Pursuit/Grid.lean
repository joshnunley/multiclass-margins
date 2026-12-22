import Pursuit.Interpolation
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
/-! The dimension-dependent grid error, with the matrix operator norm. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Pressure
open Projection.Observation Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a q : Curves ι} {J k : ℕ}

theorem norm_trace {x : Mat ι} (hx : 0 ≤ x) : ‖x‖ ≤ x.trace := by
  have hp := Matrix.nonneg_iff_posSemidef.mp hx
  have he : cfc (id : ℝ → ℝ) x = x := cfc_id ℝ x hp.isHermitian
  conv_lhs => rw [← he]
  apply norm_cfc_le hp.trace_nonneg
  intro z hz
  rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hz
  obtain ⟨i,rfl⟩ := hz
  rw [id, Real.norm_of_nonneg (hp.eigenvalues_nonneg i),hp.isHermitian.trace_eq_sum_eigenvalues]
  simpa using Finset.single_le_sum (f:=hp.isHermitian.eigenvalues)
    (fun j _ => hp.eigenvalues_nonneg j) (Finset.mem_univ i)

def node (J k : ℕ) : ℝ := k / (J:ℝ)
def left (J : ℕ) (t : ℝ) := node J ⌊t * J⌋₊
def grid (J : ℕ) (q : Curves ι) (t : ℝ) := q (left J t)

theorem left_bounds (hJ : 0 < J) (t : ℝ) (ht : 0 ≤ t) :
    0 ≤ left J t ∧ left J t ≤ t := by
  have hp : 0 < (J:ℝ) := by exact_mod_cast hJ
  unfold left node
  exact ⟨by positivity,(div_le_iff₀ hp).mpr (Nat.floor_le (mul_nonneg ht hp.le))⟩

theorem lookup (hJ : 0 < J) (t : ℝ) (ht : t ∈ Ico (node J k) (node J (k+1))) :
    left J t = node J k := by
  have hp : 0 < (J:ℝ) := by exact_mod_cast hJ
  have hn : 0 ≤ t := le_trans (by unfold node; positivity) ht.1
  have e : ⌊t * J⌋₊ = k := (Nat.floor_eq_iff (mul_nonneg hn hp.le)).mpr
    ⟨(div_le_iff₀ hp).mp ht.1,by simpa using (lt_div_iff₀ hp).mp ht.2⟩
  rw [left,e]

theorem grid_path (hJ : 0 < J) (hq : Path q) : Path (grid J q) := by
  have h : Monotone (left J) := fun _ _ ht => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (Nat.floor_mono (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))))
    (Nat.cast_nonneg _)
  obtain ⟨C,hC,hc⟩ := hq.bound
  refine ⟨hq.meas.comp_measurable h.measurable,C,hC,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := left_bounds hJ t ht.1
  exact hc _ ⟨h₁,h₂.trans ht.2⟩

theorem partial_grid (hJ : 0 < J) (hq : Path q) (hm : MonotoneOn q (Icc 0 1))
    (hk : k ≤ J) :
    (∫ t in Ico 0 (node J k), ‖q t - grid J q t‖) ≤
      ((q (node J k)).trace - (q 0).trace) / J := by
  have hp : 0 < (J:ℝ) := by exact_mod_cast hJ
  have h0 : node J 0 = 0 := by simp [node]
  have hi : IntegrableOn (fun t => ‖q t - grid J q t‖) (Ico 0 1) := by
    obtain ⟨C,_,hc⟩ := (hq.minus (grid_path hJ hq)).bound
    exact (integrable_const C).mono' (hq.minus (grid_path hJ hq)).meas.norm.aestronglyMeasurable
      ((ae_restrict_mem measurableSet_Ico).mono fun _ h => by
        rw [norm_norm]; exact hc _ (Ico_subset_Icc_self h))
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    have h₁ : 0 ≤ node J k := by unfold node; positivity
    have h₂ : node J k ≤ node J (k+1) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hp.le
    have h₃ : node J (k+1) ≤ 1 := (div_le_one hp).mpr (by exact_mod_cast hk)
    have he : node J (k+1) - node J k = (J:ℝ)⁻¹ := by
      simp only [node,Nat.cast_add,Nat.cast_one,← sub_div,add_sub_cancel_left,one_div]
    have hm' : Disjoint (Ico 0 (node J k)) (Ico (node J k) (node J (k+1))) :=
      disjoint_left.mpr fun _ hh h => hh.2.not_ge h.1
    let D := (q (node J (k+1))).trace - (q (node J k)).trace
    have hi' := hi.mono_set (Ico_subset_Ico h₁ h₃)
    have hb : (∫ t in Ico (node J k) (node J (k+1)), ‖q t - grid J q t‖) ≤ D / J := by
      have e : (∫ _ in Ico (node J k) (node J (k+1)), D) = D / J := by
        rw [setIntegral_const,Real.volume_real_Ico,max_eq_left (sub_nonneg.mpr h₂),
          he,smul_eq_mul,mul_comm,div_eq_mul_inv]
      rw [← e]
      apply integral_mono_ae hi' (integrable_const _)
      filter_upwards [ae_restrict_mem measurableSet_Ico] with t ht
      have hv : t ∈ Icc (0:ℝ) 1 := ⟨h₁.trans ht.1,ht.2.le.trans h₃⟩
      rw [grid,lookup hJ _ ht]
      refine (norm_trace (sub_nonneg.mpr (hm ⟨h₁,h₂.trans h₃⟩ hv ht.1))).trans ?_
      rw [Matrix.trace_sub]
      unfold D
      linarith [trace_inc (hm hv ⟨h₁.trans h₂,h₃⟩ ht.2.le)]
    rw [← Ico_union_Ico_eq_Ico h₁ h₂,setIntegral_union hm' measurableSet_Ico
      (hi.mono_set (Ico_subset_Ico_right (h₂.trans h₃))) hi']
    refine (add_le_add (ih (Nat.le_of_succ_le hk)) hb).trans ?_
    unfold D
    rw [← add_div]
    apply le_of_eq
    congr 1
    ring

theorem grid_error (hJ : 0 < J) (hq : Path q) (hm : MonotoneOn q (Icc 0 1))
    (h0 : 0 ≤ q 0) (h1 : q 1 ≤ 1) :
    (∫ t, ‖q t - grid J q t‖ ∂uniform) ≤ (Fintype.card ι:ℝ) / J := by
  have h := partial_grid hJ hq hm (le_refl J)
  have he : node J J = 1 := div_self (by exact_mod_cast hJ.ne')
  rw [he,← integral_Icc_eq_integral_Ico,integral_Icc_eq_integral_Ioc] at h
  refine h.trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  have h' := trace_inc h1
  have h'' := trace_inc h0
  simp only [Matrix.trace_one,Matrix.trace_zero] at h' h''
  linarith

end Projection.Pressure
#print axioms Projection.Pressure.norm_trace
#print axioms Projection.Pressure.grid_path
#print axioms Projection.Pressure.grid_error
