import Pursuit.HeadIdentity
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ}

def D (a q : ℝ → Mat ι) := (1 : Mat ι) - tail (pair a q) 0
def B (a q : ℝ → Mat ι) (s : ℝ) := D a q + tail a s + s • a s
def C (q : ℝ → Mat ι) (s : ℝ) := (1 : Mat ι) - tail q s - s • q s

/-- Equation matrixordered, with B as obtained from the tangent equation. -/
def Equation (a q : ℝ → Mat ι) : Prop :=
  ∀ v ∈ Ico (0 : ℝ) 1, B a q v*q v = a v*(1-tail q v) - head (pair a q) v

theorem Equation.expanded (h : Equation a q) (hs : s ∈ Ico (0:ℝ) 1) :
    D a q*q s + (tail a s*q s + a s*tail q s) +
      (head (pair a q) s + s • pair a q s) = a s := by
  have he := h s hs
  rw [B,Matrix.add_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.mul_sub,mul_one] at he
  rw [show pair a q s = a s*q s from rfl]
  calc
    _ = (D a q*q s + tail a s*q s + s • (a s*q s)) +
        a s*tail q s + head (pair a q) s := by abel
    _ = _ := by rw [he]; abel

theorem Equation.integrated (h : Equation a q) (ha : IntegrableOn a (Ioc 0 1))
    (hq : IntegrableOn q (Ioc 0 1)) (hp : IntegrableOn (pair a q) (Ioc 0 1))
    (hs : s ∈ Icc (0:ℝ) 1) :
    D a q*tail q s + tail a s*tail q s + (tail (pair a q) 0 - s • head (pair a q) s)
      = tail a s := by
  obtain ⟨h₁,hx⟩ := cross (localInt hs.1 ha) (localInt hs.1 hq)
  obtain ⟨h₂,hy⟩ := head_identity hs hp
  have h₃ : IntegrableOn (fun t => D a q*q t) (Ioc s 1) :=
    (localInt hs.1 hq).integrable.const_mul _
  have h₄ : IntegrableOn (fun t => D a q*q t + (tail a t*q t + a t*tail q t))
      (Ioc s 1) := h₃.integrable.add h₁
  rw [←hx,←hy,show D a q*tail q s = ∫ v in Ioc s 1, D a q*q v from
    (integral_const_mul_of_integrable (localInt hs.1 hq)).symm,
    ←integral_add h₃ h₁,←integral_add h₄ h₂]
  apply integral_congr_ae
  have hne : ∀ᵐ v : ℝ ∂volume, v ≠ 1 := by rw [ae_iff];simp
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae hne] with v hv hn
  exact h.expanded ⟨hs.1.trans hv.1.le,lt_of_le_of_ne hv.2 hn⟩

end Projection.Ordered
#print axioms Projection.Ordered.Equation.integrated
