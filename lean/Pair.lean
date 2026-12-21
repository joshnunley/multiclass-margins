import Completion

/-! An exact two-completion formula for scalar matrix prices. -/
noncomputable section
open MeasureTheory
open scoped RealInnerProductSpace
namespace Multi
variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def paired (b : ℝ) (D F : E) := ‖D‖^2+b/2*‖D-F‖^2

theorem variation {b : ℝ} (hb : 0 ≤ b) (D F e f : E) :
    (‖e‖^2 + 2*⟪e,D+b • (D-F)⟫) + (‖f‖^2 + 2*⟪f,F+b • (F-D)⟫) ≤
    (paired b (D+e) (F+f)-paired b D F)+(paired b (F+f) (D+e)-paired b F D) := by
  unfold paired
  have eq : D+e-(F+f)=(D-F)+(e-f) := by abel
  rw [norm_sub_rev (F+f) (D+e),norm_sub_rev F D,eq,
    norm_add_sq_real D e,norm_add_sq_real F f,norm_add_sq_real (D-F) (e-f)]
  simp only [inner_add_right,real_inner_smul_right,inner_sub_left,inner_sub_right,
    real_inner_comm e D,real_inner_comm e F,real_inner_comm f D,real_inner_comm f F]
  linarith [mul_nonneg hb (sq_nonneg ‖e-f‖)]

namespace Completion
variable (p : Completion Ω E)

def cost (s : Ω ≃ᵐ Ω) (Y : Ω → E) (i : Ω) :=
  paired p.β (Y i - p.z i) (Y (s i)-p.w i)
def near (i : Ω) := (p.cone i).P (p.z i)

structure Symmetric (s : Ω ≃ᵐ Ω) : Prop where
  nonneg : 0 ≤ p.β
  preserves : MeasurePreserving s p.μ p.μ
  inv : ∀ i, s (s i) = i
  label : ∀ i, p.cone (s i) = p.cone i
  swap : ∀ i, p.z (s i) = p.w i

variable {p} {s : Ω ≃ᵐ Ω}

theorem Symmetric.local_bound (g : p.Symmetric s) (Y : Ω → E) (i : Ω) :
    p.first Y i+p.first Y (s i) ≤
    (p.cost s Y i-p.cost s p.near i)+(p.cost s Y (s i)-p.cost s p.near (s i)) := by
  have hw : p.w (s i)=p.z i := by rw [← g.swap,g.inv]
  let D := (p.cone i).R (p.z i)
  let F := (p.cone i).R (p.w i)
  let e := Y i - (p.cone i).P (p.z i)
  let f := Y (s i) - (p.cone i).P (p.w i)
  have h := variation g.nonneg D F e f
  have e1 : D+e=Y i-p.z i := by unfold D e Projection.R; abel
  have e2 : F+f=Y (s i)-p.w i := by unfold F f Projection.R; abel
  rw [e1,e2] at h
  simp only [first,error,cost,near,Projection.tilted,g.label,g.inv,g.swap,hw]
  exact h

theorem Symmetric.expand (g : p.Symmetric s) {Y : Ω → E}
    (h : Integrable (p.first Y) p.μ)
    (hy : Integrable (p.cost s Y) p.μ) (hn : Integrable (p.cost s p.near) p.μ) :
    (∫ i, p.first Y i ∂p.μ) ≤ (∫ i, p.cost s Y i ∂p.μ)-(∫ i, p.cost s p.near i ∂p.μ) := by
  let F := p.first Y
  let G := fun i => p.cost s Y i - p.cost s p.near i
  have hg : Integrable G p.μ := hy.sub hn
  have aux (f : Ω → ℝ) (hf : Integrable f p.μ) :
      Integrable (fun i => f (s i)) p.μ :=
    (g.preserves.integrable_comp hf.aestronglyMeasurable).mpr hf
  have hle := integral_mono (h.add (aux F h)) (hg.add (aux G hg)) (g.local_bound Y)
  change (∫ i, F i+F (s i) ∂p.μ) ≤ (∫ i, G i+G (s i) ∂p.μ) at hle
  rw [integral_add h (aux F h), integral_add hg (aux G hg),
    g.preserves.integral_comp s.measurableEmbedding F,
    g.preserves.integral_comp s.measurableEmbedding G] at hle
  rw [← integral_sub hy hn]
  change (∫ i, F i ∂p.μ) ≤ ∫ i, G i ∂p.μ
  change (∫ i, F i ∂p.μ)+(∫ i, F i ∂p.μ) ≤ (∫ i, G i ∂p.μ)+(∫ i, G i ∂p.μ) at hle
  linarith

end Completion
end Multi
#print axioms Multi.variation
#print axioms Multi.Completion.Symmetric.local_bound
#print axioms Multi.Completion.Symmetric.expand
