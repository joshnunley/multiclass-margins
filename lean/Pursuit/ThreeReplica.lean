import Pursuit.OrderedInverse
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ}

/-- The conditional right-hand side obtained from the four pieces
of the genealogy law, in the order of frametangent.tex. -/
def response (a q : ℝ → Mat ι) (s : ℝ) :=
  a s*(1-(q s)^2) - (∫ v in Ioc 0 s, a v*(q v-q v*q s))
    - s • (a s*(q s-(q s)^2)) -
    (∫ v in Ioc s 1, (a v*(q s-q v*q s)+a s*(q v-(q s)^2)))

theorem first_piece (hs : s ≤ 1) (hp : IntegrableOn (pair a q) (Ioc 0 1)) :
    (∫ v in Ioc 0 s, a v*(q v-q v*q s)) =
      head (pair a q) s - head (pair a q) s*q s := by
  have hh := hp.mono_set (Ioc_subset_Ioc_right hs)
  have he (v : ℝ) : a v*(q v-q v*q s) = pair a q v - pair a q v*q s := by
    rw [Matrix.mul_sub,←Matrix.mul_assoc]; rfl
  simp_rw [he]
  rw [integral_sub hh (hh.integrable.mul_const _),integral_mul_const_of_integrable hh]
  rfl

theorem last_piece (hs : s ∈ Icc (0:ℝ) 1)
    (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1)) :
    (∫ v in Ioc s 1, (a v*(q s-q v*q s)+a s*(q v-(q s)^2))) =
      tail a s*q s - tail (pair a q) s*q s +
        (a s*tail q s - (1-s) • (a s*(q s)^2)) := by
  have he (v : ℝ) : a v*(q s-q v*q s)+a s*(q v-(q s)^2) =
      a v*q s - pair a q v*q s + (a s*q v - a s*(q s)^2) := by
    rw [Matrix.mul_sub,Matrix.mul_sub,←Matrix.mul_assoc];rfl
  have h₁ := (localInt hs.1 ha).integrable.mul_const (q s)
  have h₂ := (localInt hs.1 hp).integrable.mul_const (q s)
  have h₃ := (localInt hs.1 hq).integrable.const_mul (a s)
  have h₄ := integrable_const (μ := volume.restrict (Ioc s 1)) (a s*(q s)^2)
  have h₅ : IntegrableOn (fun v => a v*q s - pair a q v*q s) (Ioc s 1) := h₁.sub h₂
  have h₆ : IntegrableOn (fun v => a s*q v - a s*(q s)^2) (Ioc s 1) := h₃.sub h₄
  simp_rw [he]
  rw [integral_add h₅ h₆,integral_sub h₁ h₂,integral_sub h₃ h₄,
    integral_mul_const_of_integrable (localInt hs.1 ha),
    integral_mul_const_of_integrable (localInt hs.1 hp),
    integral_const_mul_of_integrable (localInt hs.1 hq),setIntegral_const,
    Real.volume_real_Ioc,max_eq_left (sub_nonneg.mpr hs.2)]
  rfl

theorem response_formula (hs : s ∈ Icc (0:ℝ) 1)
    (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1)) :
    response a q s = q s + (a s*(1-tail q s)-head (pair a q) s) - B a q s*q s := by
  have h : head (pair a q) s + tail (pair a q) s = tail (pair a q) 0 := split hp hs
  rw [response,first_piece hs.2 hp,last_piece hs ha hq hp,B,D,←h]
  simp only [Matrix.add_mul,Matrix.sub_mul,Matrix.mul_sub,one_mul,mul_one,Matrix.smul_mul,
    sub_smul,one_smul,smul_sub]
  abel

end Projection.Ordered
#print axioms Projection.Ordered.response_formula
