import Pursuit.CascadeLevel
/-! Total masses for successive branching levels. The next parent needs
fractional moments strictly below the current parameter, never the mean. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {A : Type} [MeasurableSpace A]
  {κ : Measure A} {μ : Measure (Cloud A)} [IsProbabilityMeasure κ] [IsProbabilityMeasure μ]
  {s t : ℝ} {w : A → ℝ}

structure Mass (t : ℝ) (κ : Measure A) (w : A → ℝ) : Prop where
  meas : Measurable w
  pos : ∀ᵐ x ∂κ, 0 < w x
  power : ∀ a : ℝ, 0 < a → a < t → Integrable (fun x => w x ^ a) κ
  square : MemLp (fun x => Real.log (w x)) 2 κ

theorem Mass.unit (κ : Measure A) [IsProbabilityMeasure κ] : Mass 1 κ (fun _ => 1) :=
  ⟨measurable_const,Eventually.of_forall fun _ => zero_lt_one,
    fun _ _ _ => integrable_const _,memLp_const _⟩

theorem Mass.constant (hw : Mass t κ w) {c : ℝ} (hc : 0 < c) :
    Mass t κ (fun z => c*w z) := by
  refine ⟨hw.meas.const_mul _,hw.pos.mono (fun _ h => mul_pos hc h),fun a ha ht => ?_,?_⟩
  · refine ((hw.power a ha ht).const_mul (c^a)).congr ?_
    filter_upwards [hw.pos] with x hx
    exact (Real.mul_rpow hc.le hx.le).symm
  refine ((memLp_const (Real.log c)).add hw.square).ae_eq ?_
  filter_upwards [hw.pos] with x hx
  exact (Real.log_mul hc.ne' hx.ne').symm

omit [IsProbabilityMeasure κ] in
theorem Mass.comp {B : Type} [MeasurableSpace B] {ν : Measure B} {T : B → A}
    (hw : Mass t κ w) (h : MeasurePreserving T ν κ) : Mass t ν (w ∘ T) :=
  ⟨hw.meas.comp h.measurable,h.quasiMeasurePreserving.ae hw.pos,
    fun a ha ht => h.integrable_comp_of_integrable (hw.power a ha ht),
    hw.square.comp_measurePreserving h⟩

omit [IsProbabilityMeasure κ] in
theorem Mass.congr {v : A → ℝ} (hw : Mass t κ w) (hv : Measurable v) (he : w =ᵐ[κ] v) :
    Mass t κ v := by
  refine ⟨hv,hw.pos.mp (he.mono (fun _ h => fun e => h ▸ e)),fun a ha ht => ?_,?_⟩
  · exact (hw.power a ha ht).congr (he.mono fun _ h => congrArg (· ^ a) h)
  exact hw.square.ae_eq (he.mono fun _ h => congrArg Real.log h)

omit [IsProbabilityMeasure κ] in
theorem Mass.log_step (hw : Mass t κ w) (hs : 0 < s) (ht : s < t) :
    FiniteStep s κ (fun x => Real.log (w x)) := by
  refine ⟨hs,hw.meas.log,(hw.power _ hs ht).congr ?_⟩
  filter_upwards [hw.pos] with x hx
  rw [mul_comm,Real.exp_mul,Real.exp_log hx]

theorem Mass.parent [StandardBorelSpace A] [Nonempty A]
    (hw : Mass t κ w) (hs : 0 < s) (hst : s < t) (ht : t ≤ 1) (hp : Process s κ μ) :
    Mass s μ (fun x => total x w) := by
  let g := fun x => Real.log (w x)
  have h := hw.log_step hs hst
  have hs' := hst.trans_le ht
  obtain ⟨y,hr,hy,_,_⟩ := branch_auto h hs' hp.ppp hp.sorted
  have := h.probability
  have hbase : Mass s μ (fun z => mass (logs (y z))) :=
    ⟨mass_meas.comp (measurable_pi_lambda _ fun i => (hy.meas i).snd),
      (mass_log hs hs' hy).1,fun _ ha hb => (fractional hs' ha hb hy).2,
      log_square hs hs' hy⟩
  refine (hbase.constant (Real.exp_pos (up s κ g))).congr (total_meas hw.meas) ?_
  have ha := all_marks hs hp.ppp (measurableSet_lt measurable_const hw.meas) hw.pos
  filter_upwards [hr.perm,ha] with x hx he
  obtain ⟨e,he'⟩ := hx
  have eq := shift_mass (x:=x) (z:=y x) (f:=g) (a:=up s κ g) e he'
  rw [←eq]
  exact tsum_congr fun i => by rw [show g (x i).1 = Real.log (w (x i).1) from rfl,
    Real.exp_log (show 0 < w (x i).1 from he i)]

end Projection.Cascade
#print axioms Projection.Cascade.Mass.unit
#print axioms Projection.Cascade.Mass.log_step
#print axioms Projection.Cascade.Mass.parent
