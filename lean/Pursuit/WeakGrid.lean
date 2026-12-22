import Pursuit.WeakEdges
/-! Compactify the grid parameters only for constructing the limiting
clock. Monotonicity and pointwise refinement below 1 suffice, even if
the prescribed value of the grid at 1 is not itself 1. -/
open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace Projection.Clock.Weak
open Projection.Observation
def keep (x : ℝ) := min 1 (max 0 x)
theorem keep_mono : Monotone keep := fun _ _ h => min_le_min le_rfl (max_le_max le_rfl h)
theorem keep_bound (x : ℝ) : keep x ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

variable {b : ℕ → ℝ → ℝ} (h : Refine b)
include h in
theorem clamp (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
    Tendsto (fun n => keep (b n x)) atTop (𝓝 x) := by
  have c : Continuous keep := by unfold keep; fun_prop
  have e : keep x = x := by rw [keep,max_eq_right hx.1,min_eq_right hx.2.le]
  have t := (c.tendsto x).comp (h.shrink x hx)
  rw [e] at t
  exact t
include h
theorem diagonal (m : ∀ n, Monotone (b n)) :
    Tendsto (fun n => keep (b n 1)) atTop (𝓝 1) := by
  apply tendsto_order.mpr
  constructor
  · intro t ht
    obtain ⟨x,hx,hx'⟩ := exists_between (max_lt zero_lt_one ht)
    have e : x ∈ Ico (0:ℝ) 1 := ⟨(max_lt_iff.mp hx).1.le,hx'⟩
    filter_upwards [(clamp h x e).eventually (lt_mem_nhds (max_lt_iff.mp hx).2)] with n hn
    exact hn.trans_le (keep_mono (m n hx'.le))
  · intro t ht
    exact Eventually.of_forall fun _ => (keep_bound _).2.trans_lt ht

def marginal {b : ℕ → ℝ → ℝ} (h : Refine b) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨uniform.map (keep ∘ b n),Measure.isProbabilityMeasure_map
    (keep_mono.measurable.comp (h.meas n)).aemeasurable⟩

abbrev target : ProbabilityMeasure ℝ := ⟨uniform,inferInstance⟩

theorem edge_limit : Tendsto (marginal h) atTop (𝓝 target) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have e (n : ℕ) : (∫ x, f x ∂(marginal h n : Measure ℝ)) =
      ∫ t, f (keep (b n t)) ∂uniform :=
    integral_map (keep_mono.measurable.comp (h.meas n)).aemeasurable f.continuous.aestronglyMeasurable
  simp_rw [e]
  apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
  · exact fun n => (f.continuous.measurable.comp
      (keep_mono.measurable.comp (h.meas n))).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  filter_upwards [inside] with x hx
  exact (f.continuous.tendsto x).comp (clamp h x hx)

end Projection.Clock.Weak
#print axioms Projection.Clock.Weak.diagonal
#print axioms Projection.Clock.Weak.edge_limit
