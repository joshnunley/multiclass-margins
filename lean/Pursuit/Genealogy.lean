import Pursuit.TraceScore
/-! The four branches of the conditional genealogy law. Given s = v₁₂,
take a uniform coordinate v and a fair coin. The last two arguments
of F are v₁₃ and v₂₃ in that order. -/
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator Topology MatrixOrder BoundedContinuousFunction
noncomputable section
namespace Projection.Ordered
open Projection.Observation
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {a q : ℝ → Mat ι} {z : ℝ → ℝ} {s : ℝ}

def choices (F : ℝ → ℝ → ℝ → Mat ι) (s v : ℝ) :=
  if v ≤ s then F s v v + F s s s else F s v s + F s s v
def triple (F : ℝ → ℝ → ℝ → Mat ι) :=
  (2:ℝ)⁻¹ • ∫ s, ∫ v, choices F s v ∂uniform ∂uniform
def third (a q : ℝ → Mat ι) (s u v : ℝ) := a u * (q v - q u * q s)
def mainTerm (a q : ℝ → Mat ι) (s : ℝ) := a s * (1-(q s)^2) - q s

theorem Path.test_int (ha : Path a) (hz : Score z) (g : ℝ →ᵇ ℝ) :
    Integrable (fun s => g (z s) • a s) uniform := by
  obtain ⟨C,_,hb⟩ := ha.bound
  apply (integrable_const (‖g‖ * C)).mono'
    (((g.continuous.measurable.comp hz.meas).stronglyMeasurable.smul ha.meas).aestronglyMeasurable)
  filter_upwards [inside] with s hs
  change ‖g (z s) • a s‖ ≤ _
  rw [norm_smul]
  exact mul_le_mul (g.norm_coe_le_norm _) (hb s (Ico_subset_Icc_self hs))
    (norm_nonneg _) (norm_nonneg _)

theorem Path.main_term (ha : Path a) (hq : Path q) : Path (mainTerm a q) := by
  change Path (fun s => a s * (1-(q s)^2) - q s)
  simp only [pow_two]
  exact (ha.times ((Path.const 1).minus (hq.times hq))).minus hq

theorem conditional (ha : Path a) (hq : Path q) (hs : s ∈ Icc (0:ℝ) 1) :
    (∫ v, choices (third a q) s v ∂uniform) = mainTerm a q s - defect a q s := by
  let F := third a q
  have hconst : Path (fun _ => q s) := Path.const _
  have first : Path (fun v => F s v v) := ha.times (hq.minus (hq.times hconst))
  have left : Path (fun v => F s v s) := ha.times (hconst.minus (hq.times hconst))
  have right : Path (fun v => F s s v) := (Path.const _).times (hq.minus (hconst.times hconst))
  have low : IntegrableOn (fun v => F s v v) (Ioc 0 s) :=
    first.int.mono_set (Ioc_subset_Ioc_right hs.2)
  have high : IntegrableOn (fun v => F s v s + F s s v) (Ioc s 1) :=
    localInt hs.1 (left.plus right).int
  have low' : (∫ v in Ioc 0 s, choices F s v) =
      (∫ v in Ioc 0 s, F s v v) + s • F s s s := by
    have he : (∫ v in Ioc 0 s, choices F s v) =
        ∫ v in Ioc 0 s, F s v v + F s s s := by
      apply setIntegral_congr_fun measurableSet_Ioc
      intro v hv
      exact if_pos hv.2
    rw [he,integral_add low (integrable_const _),setIntegral_const,
      Real.volume_real_Ioc,sub_zero,max_eq_left hs.1]
  have high' : (∫ v in Ioc s 1, choices F s v) = ∫ v in Ioc s 1, F s v s + F s s v := by
    exact setIntegral_congr_fun measurableSet_Ioc (fun _ hv => if_neg (not_le.mpr hv.1))
  have hi : IntegrableOn (choices F s) (Ioc 0 1) := by
    rw [← Ioc_union_Ioc_eq_Ioc hs.1 hs.2]
    apply IntegrableOn.union
    · exact (low.integrable.add (integrable_const (F s s s))).congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hv => (if_pos hv.2).symm)
    · exact high.integrable.congr
        ((ae_restrict_mem measurableSet_Ioc).mono fun _ hv => (if_neg (not_le.mpr hv.1)).symm)
  change (∫ v in Ioc 0 1, choices F s v) = _
  rw [← show (∫ v in Ioc 0 s, choices F s v) + (∫ v in Ioc s 1, choices F s v) =
        ∫ v in Ioc 0 1, choices F s v from split hi hs,low',high',
    defect_eq hs ha.int hq.int (ha.times hq).int]
  simp only [F,response,mainTerm,third,pow_two]
  abel

/-- The unconditioned third-replica term times its denominator
multiplicity of two. -/
theorem averaged (ha : Path a) (hq : Path q) (g : ℝ → ℝ) :
    (2:ℝ) • triple (fun s u v => g s • third a q s u v) =
      ∫ s, g s • (mainTerm a q s - defect a q s) ∂uniform := by
  rw [triple,smul_inv_smul₀ (by norm_num : (2:ℝ) ≠ 0)]
  apply integral_congr_ae
  filter_upwards [inside] with s hs
  rw [← conditional ha hq (Ico_subset_Icc_self hs),← integral_smul]
  apply integral_congr_ae
  filter_upwards with v
  by_cases h : v ≤ s <;> simp [choices,h,smul_add]

def Tested (z : ℝ → ℝ) (a q : ℝ → Mat ι) : Prop :=
  ∀ g : ℝ →ᵇ ℝ, (∫ s, g (z s) • mainTerm a q s ∂uniform) =
    (2:ℝ) • triple (fun s u v => g (z s) • third a q s u v)

theorem conditioned (ha : Path a) (hq : Path q) (hz : Score z)
    (hf : Flat z a q) (ht : Tested z a q) :
    ∀ᵐ t ∂uniform, q t = response a q t := by
  apply observable_equation ha hq hz hf
  intro g
  have he := ht g
  rw [averaged ha hq (fun s => g (z s))] at he
  simp only [smul_sub] at he
  rw [integral_sub ((ha.main_term hq).test_int hz g) ((ha.error hq).test_int hz g)] at he
  exact (sub_eq_self.mp he.symm)
end Projection.Ordered
#print axioms Projection.Ordered.conditional
#print axioms Projection.Ordered.averaged
#print axioms Projection.Ordered.conditioned
