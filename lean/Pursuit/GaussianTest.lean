import Mathlib.Probability.Distributions.Gaussian.Multivariate
/-! A covariance parameter on a compact space of observed arrays. There is
no nonsingularity restriction and no topology on the mark space. -/
open MeasureTheory ProbabilityTheory Matrix Filter Set
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Replica
abbrev Vec (ι : Type) [Fintype ι] := EuclideanSpace ℝ ι

structure Channel where
  K : Type
  [top : TopologicalSpace K]
  [fc : FirstCountableTopology K]
  [compact : CompactSpace K]
  ι : Type
  [fin : Fintype ι]
  [dec : DecidableEq ι]
  S : K → Matrix ι ι ℝ
  cont : Continuous S
  psd : ∀ x, (S x).PosSemidef
  Θ : Type
  [ms : MeasurableSpace Θ]
  marks : Measure Θ
  [prob : IsProbabilityMeasure marks]

attribute [instance] Channel.top Channel.fc Channel.compact Channel.fin Channel.dec
  Channel.ms Channel.prob
namespace Channel
variable (c : Channel)
abbrev E := Vec c.ι
abbrev samples := c.marks.prod (stdGaussian c.E)
abbrev law (x : c.K) := c.marks.prod (multivariateGaussian 0 (c.S x))
def root (x : c.K) : c.E →L[ℝ] c.E := (toEuclideanCLM (𝕜:=ℝ) (n:=c.ι)) (CFC.sqrt (c.S x))
def transport (x : c.K) (z : c.Θ × c.E) : c.Θ × c.E := (z.1,c.root x z.2)

theorem root_cont : Continuous c.root := by
  have h : Continuous (fun x => CFC.sqrt (c.S x)) :=
    CFC.continuousOn_sqrt.comp_continuous c.cont (fun x => (c.psd x).nonneg)
  have t : Continuous (fun M : Matrix c.ι c.ι ℝ => (toEuclideanCLM (𝕜:=ℝ) (n:=c.ι)) M) :=
    (toEuclideanCLM (𝕜:=ℝ) (n:=c.ι)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact t.comp h

theorem transported (x : c.K) :
    MeasurePreserving (c.transport x) c.samples (c.law x) := by
  have h : MeasurePreserving (c.root x) (stdGaussian c.E)
      (multivariateGaussian 0 (c.S x)) := by
    refine ⟨(c.root x).measurable,?_⟩
    simp only [multivariateGaussian,zero_add,root]
  exact (MeasurePreserving.id c.marks).prod h

structure Test where
  f : c.K → c.Θ × c.E → ℝ
  meas : ∀ x, Measurable (f x)
  cont : ∀ θ, Continuous (fun p : c.K × c.E => f p.1 (θ,p.2))
  C : ℝ
  pos : 0 ≤ C
  d : ℕ
  growth : ∀ x θ z, ‖f x (θ,z)‖ ≤ C * (1 + ‖z‖ ^ d)

namespace Test
variable {c} (f : c.Test)
def avg (x : c.K) := ∫ z, f.f x z ∂c.law x

theorem envelope :
    ∃ g : c.Θ × c.E → ℝ, Integrable g c.samples ∧
      ∀ x z, ‖f.f x (c.transport x z)‖ ≤ g z := by
  obtain ⟨A,hA⟩ := isCompact_univ.exists_bound_of_continuousOn c.root_cont.continuousOn
  have hA' (x) := hA x (mem_univ _)
  have hi : Integrable (fun z : c.E => ‖z‖ ^ f.d) (stdGaussian c.E) := by
    by_cases h : f.d = 0
    · simp [h]
    exact (IsGaussian.memLp_id (stdGaussian c.E) f.d (by simp)).integrable_norm_pow h
  refine ⟨fun z => f.C * (1 + A ^ f.d * ‖z.2‖ ^ f.d),
    ((integrable_const (1:ℝ)).add ((hi.comp_snd c.marks).const_mul (A ^ f.d))).const_mul _,
    fun x z => ?_⟩
  refine (f.growth x z.1 (c.root x z.2)).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) f.pos)
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (((c.root x).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (hA' x) (norm_nonneg _))) _

theorem integrable (x : c.K) : Integrable (f.f x) (c.law x) := by
  obtain ⟨g,hg,h⟩ := f.envelope
  apply ((c.transported x).integrable_comp (f.meas x).aestronglyMeasurable).mp
  exact hg.mono' ((f.meas x).comp (c.transported x).measurable).aestronglyMeasurable
    (Eventually.of_forall (h x))

theorem avg_cont : Continuous f.avg := by
  obtain ⟨g,hg,h⟩ := f.envelope
  have he : f.avg = fun x => ∫ z, f.f x (c.transport x z) ∂c.samples := by
    ext x
    unfold avg
    rw [← (c.transported x).map_eq,integral_map (c.transported x).measurable.aemeasurable
      (f.meas x).aestronglyMeasurable]
  rw [he]
  refine continuous_of_dominated (fun x =>
    ((f.meas x).comp (c.transported x).measurable).aestronglyMeasurable)
    (fun x => Eventually.of_forall (h x)) hg (Eventually.of_forall fun z => ?_)
  exact (f.cont z.1).comp (continuous_id.prodMk (c.root_cont.clm_apply continuous_const))

def normTest : c.Test where
  f x z := ‖f.f x z‖
  meas x := (f.meas x).norm
  cont θ := (f.cont θ).norm
  C := f.C
  pos := f.pos
  d := f.d
  growth x θ z := by simpa only [norm_norm] using f.growth x θ z

theorem first_bound : ∃ B : ℝ, 0 < B ∧ ∀ x, (∫ z, ‖f.f x z‖ ∂c.law x) ≤ B := by
  obtain ⟨B,hB⟩ := isCompact_univ.exists_bound_of_continuousOn f.normTest.avg_cont.continuousOn
  exact ⟨max B 1,lt_of_lt_of_le zero_lt_one (le_max_right _ _),fun x =>
    (le_abs_self _).trans ((hB x (mem_univ _)).trans (le_max_left _ _))⟩
end Test
end Channel
end Projection.Replica
#print axioms Projection.Replica.Channel.root_cont
#print axioms Projection.Replica.Channel.transported
#print axioms Projection.Replica.Channel.Test.envelope
#print axioms Projection.Replica.Channel.Test.integrable
#print axioms Projection.Replica.Channel.Test.avg_cont
#print axioms Projection.Replica.Channel.Test.first_bound
