import Pursuit.PoissonMoment
open MeasureTheory Set Filter
open scoped ENNReal Topology
noncomputable section
namespace Projection.Cascade
variable {Ω A : Type} [MeasurableSpace Ω] [MeasurableSpace A]
  {μ : Measure Ω} {κ : Measure A} {s a : ℝ} {p : Ω → ℕ → A × ℝ}

theorem power_inc (ha : 0 < a) (ha' : a ≤ 1) (x y : ℝ) (hx : 1 ≤ x) :
    (x + Real.exp y)^a ≤ x^a + control a y := by
  have hx' : 0 < x := zero_lt_one.trans_le hx
  have hy := Real.exp_pos y
  have hxy := le_add_of_nonneg_right (a:=x) hy.le
  rw [control]
  split
  · have h := sub_nonpos.mpr ha'
    have e := Real.rpow_le_rpow_of_nonpos hx' hxy h
    have e' : x ^ (a-1) ≤ (1:ℝ) := by
      simpa using Real.rpow_le_rpow_of_exponent_le hx h
    have rep (z : ℝ) (hz : 0 < z) : z^a = z*z^(a-1) := by
      calc
        _ = z^(1+(a-1)) := by rw [show 1+(a-1) = a by ring]
        _ = _ := by rw [Real.rpow_add hz,Real.rpow_one]
    rw [rep _ (hx'.trans_le hxy),rep _ hx',add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left e hx'.le)
      (mul_le_of_le_one_right hy.le (e.trans e'))
  · rw [mul_comm a y,Real.exp_mul]
    exact Real.rpow_add_le_add_rpow hx'.le hy.le ha.le ha'

theorem control_mass {x : ℕ → ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (h : Summable fun i => control a (x i)) :
    Summable (fun i => Real.exp (x i)) ∧ 0 < mass x ∧
      (mass x)^a ≤ 1 + ∑' i, control a (x i) := by
  have he (b : Finset ℕ) : (1 + ∑ i ∈ b, Real.exp (x i))^a ≤
      1 + ∑ i ∈ b, control a (x i) := by
    induction b using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.sum_insert hi,Finset.sum_insert hi,add_comm (Real.exp _),
        add_comm (control _ _),←add_assoc,←add_assoc]
      exact (power_inc ha ha' _ _ (le_add_of_nonneg_right
        (Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le))).trans
          (add_le_add ih le_rfl)
  have hc : 0 ≤ 1 + ∑' i, control a (x i) := add_nonneg zero_le_one (tsum_nonneg
    fun _ => control_pos _ _)
  have hle (b : Finset ℕ) : ∑ i ∈ b, Real.exp (x i) ≤ (1 + ∑' i, control a (x i)) ^ a⁻¹ := by
    refine (le_add_of_nonneg_left zero_le_one).trans ?_
    refine (Real.le_rpow_inv_iff_of_pos (by positivity) hc ha).mpr ((he b).trans ?_)
    exact add_le_add le_rfl (h.sum_le_tsum _ fun _ _ => control_pos _ _)
  have hm := summable_of_sum_le (fun _ => (Real.exp_pos _).le) hle
  have hp : 0 < mass x := (Real.exp_pos _).trans_le (hm.le_tsum 0 fun _ _ => (Real.exp_pos _).le)
  exact ⟨hm,hp,(Real.le_rpow_inv_iff_of_pos hp.le hc ha).mp
    (le_of_tendsto hm.hasSum (Eventually.of_forall hle))⟩

theorem fractional [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
    (hs : s < 1) (ha : 0 < a) (ha' : a < s) (h : PPP μ (intensity s κ) p) :
    (∀ᵐ w ∂μ, 0 < mass (logs (p w))) ∧
      Integrable (fun w => (mass (logs (p w)))^a) μ := by
  obtain ⟨he,hi⟩ := total_control (ha.trans ha') hs ha' h
  have hm := he.mono fun w hw => (control_mass (x:=logs (p w)) ha (ha'.trans hs).le hw).2
  refine ⟨hm.mono fun _ hw => hw.1,?_⟩
  apply ((integrable_const 1).add hi).mono'
  · exact ((mass_meas.comp (measurable_pi_lambda _ fun i =>
      (h.meas i).snd)).pow_const a).aestronglyMeasurable
  filter_upwards [hm] with w hw
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hw.1.le _)]
  exact hw.2
end Projection.Cascade
#print axioms Projection.Cascade.power_inc
#print axioms Projection.Cascade.control_mass
#print axioms Projection.Cascade.fractional
