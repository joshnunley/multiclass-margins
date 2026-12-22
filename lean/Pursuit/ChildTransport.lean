import Pursuit.MassSquare
/-! Marks may encode an entire subtree. A transformation of child marks
preserving their law can be applied at every child, prior to the parent
shift. A.e. properties of the original mark survive simultaneously. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Cascade
variable {Ω A B : Type} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
  {μ : Measure Ω} {κ : Measure A} {ν : Measure B} {s : ℝ} {p : Ω → ℕ → A × ℝ}

abbrev Cloud (A : Type) := ℕ → A × ℝ

def push (T : A → B) (z : A × ℝ) := (T z.1,z.2)
def remap (T : A → B) (p : Cloud A) (i : ℕ) := push T (p i)
def total (p : Cloud A) (w : A → ℝ) := ∑' i, Real.exp (p i).2 * w (p i).1

theorem total_meas {w : A → ℝ} (hw : Measurable w) :
    Measurable (fun x : Cloud A => total x w) :=
  Measurable.tsum fun i => (measurable_pi_apply i).snd.exp.mul (hw.comp (measurable_pi_apply i).fst)

theorem push_law {T : A → B} (ht : MeasurePreserving T κ ν) (s : ℝ) :
    MeasurePreserving (push T) (intensity s κ) (intensity s ν) := by
  have hm : Measurable (push T) := (ht.measurable.comp measurable_fst).prodMk measurable_snd
  refine ⟨hm,?_⟩
  ext t h
  let f := t.indicator (fun _ => (1:ℝ≥0∞))
  have hf : Measurable f := measurable_const.indicator h
  have e (η : Measure (B × ℝ)) : η t = ∫⁻ x, f x ∂η := (lintegral_indicator_one h).symm
  rw [e,e (intensity _ ν),lintegral_map hf hm,
    intensity_eval (F:=fun z => f (push T z)) _ _ (hf.comp hm),intensity_eval _ _ hf]
  have hk : Measurable (fun b => ∫⁻ x, rate s x * f (b,x)) :=
    (((rate_meas s).comp measurable_snd).mul hf).lintegral_prod_right'
  rw [←ht.map_eq,lintegral_map hk ht.measurable]
  rfl

theorem all_marks [IsProbabilityMeasure κ] (hs : 0 < s)
    (h : PPP μ (intensity s κ) p) {P : A → Prop}
    (hP : MeasurableSet {x | P x}) (he : ∀ᵐ x ∂κ, P x) :
    ∀ᵐ w ∂μ, ∀ i, P (p w i).1 := by
  have hm : ∀ᵐ z ∂intensity s κ, P z.1 := by
    have ha : ∀ᵐ z : A × ℝ ∂κ.prod volume, P z.1 := Measure.quasiMeasurePreserving_fst.ae he
    exact ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp ha))
  rw [←intensity_measure hs h,Measure.ae_sum_iff] at hm
  exact ae_all_iff.mpr fun i => (ae_map_iff (h.meas i).aemeasurable
    (measurable_fst hP)).mp (hm i)

omit [MeasurableSpace A] [MeasurableSpace B] in
theorem telescope {w : A → ℝ} {v f : B → ℝ} {T : A → B} {x : Cloud A}
    {y : Cloud B} {r : ℝ}
    (h : ∀ i, w (x i).1 = Real.exp (f (T (x i).1)) * v (T (x i).1))
    (e : Equiv.Perm ℕ) (he : ∀ i, y i =
      (T (x (e i)).1, (x (e i)).2 + (f (T (x (e i)).1) - r))) :
    total x w = Real.exp r * total y v := by
  unfold total
  rw [←e.tsum_eq (fun i => Real.exp (x i).2 * w (x i).1),←tsum_mul_left]
  apply tsum_congr
  intro i
  rw [he,h]
  simp only [← mul_assoc,← Real.exp_add]
  rw [show r + ((x (e i)).2 + (f (T (x (e i)).1) - r)) =
      (x (e i)).2 + f (T (x (e i)).1) by ring]

end Projection.Cascade
#print axioms Projection.Cascade.push_law
#print axioms Projection.Cascade.all_marks
#print axioms Projection.Cascade.telescope
