import Normal
/-! Weighted Cauchy for a prediction grid. The telescoping estimate is
uniform over all partitions and includes any predictable initial mean. -/
noncomputable section
namespace Multi.Rare
open Finset
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem dual_step {w : ℝ} (hw : 0 < w) (t : ℝ) (x y : E) :
    2*t*⟪x,y⟫ ≤ w*‖x‖^2+t^2*(‖y‖^2/w) := by
  have h := sq_nonneg ‖w • x - t • y‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    mul_pow,mul_pow,sq_abs,sq_abs,real_inner_smul_left,real_inner_smul_right] at h
  field_simp
  linarith

theorem refund {x y p m : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hp : 0 ≤ p) (hm : m ≤ p*x^2) :
    m/x-m/y ≤ p*(y-x) := by
  have hy := hx.trans_le hxy
  field_simp
  linarith [mul_le_mul_of_nonneg_right hm (sub_nonneg.mpr hxy),
    mul_nonneg (mul_nonneg hp hx.le) (sq_nonneg (y-x))]

/-- Date 0 represents the zero predictor. The first charged increment
can be the full initial conditional expectation. -/
structure Grid (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (p : ℝ) where
  w : ℕ → ℝ
  X : ℕ → E
  Y : ℕ → E
  startX : X 0=0
  startY : Y 0=0
  pos : ∀ i, 0 < w i
  ordered : Monotone w
  small : ∀ i, w i ≤ 1
  moment : ∀ i, ‖Y i‖^2 ≤ p*(w i)^2
  nonlinear : ∀ i, ⟪Y i,Y (i+1)-Y i⟫ = 0
  cross : ∀ i, ⟪X i,Y (i+1)-Y i⟫ = 0
  cross' : ∀ i, ⟪X (i+1)-X i,Y i⟫ = 0

namespace Grid
variable {p : ℝ} (g : Grid E p)

def primal (n : ℕ) := ∑ i ∈ range n, g.w (i+1)*‖g.X (i+1)-g.X i‖^2
def dual (n : ℕ) := ∑ i ∈ range n, ‖g.Y (i+1)-g.Y i‖^2/g.w (i+1)

theorem predict (i : ℕ) : ‖g.Y (i+1)-g.Y i‖^2 = ‖g.Y (i+1)‖^2-‖g.Y i‖^2 := by
  have h := g.nonlinear i
  rw [inner_sub_right,real_inner_self_eq_norm_sq] at h
  rw [norm_sub_sq_real,real_inner_comm,sub_eq_zero.mp h]
  ring

theorem summation (hp : 0 ≤ p) (n : ℕ) :
    g.dual n ≤ p*g.w n + ‖g.Y n‖^2/g.w n := by
  induction n with
  | zero =>
    simpa [dual,g.startY] using mul_nonneg hp (g.pos 0).le
  | succ n ih =>
    have h := refund (g.pos n) (g.ordered (Nat.le_succ n)) hp (g.moment n)
    rw [dual,sum_range_succ,g.predict,sub_div]
    unfold dual at ih
    linarith

theorem reciprocal (hp : 0 ≤ p) (n : ℕ) : g.dual n ≤ 2*p := by
  have h : ‖g.Y n‖^2/g.w n ≤ p*g.w n := by
    rw [div_le_iff₀ (g.pos n)]
    linarith [g.moment n]
  linarith [g.summation hp n,mul_le_mul_of_nonneg_left (g.small n) hp]

theorem weighted (t : ℝ) (n : ℕ) :
    2*t*⟪g.X n,g.Y n⟫ ≤ g.primal n+t^2*g.dual n := by
  induction n with
  | zero => simp [primal,dual,g.startX]
  | succ n ih =>
    have h := dual_step (g.pos (n+1)) t (g.X (n+1)-g.X n) (g.Y (n+1)-g.Y n)
    have e : ⟪g.X (n+1)-g.X n,g.Y (n+1)-g.Y n⟫ =
        ⟪g.X (n+1),g.Y (n+1)⟫-⟪g.X n,g.Y n⟫ := by
      rw [inner_sub_right,g.cross',sub_zero,inner_sub_left]
      have hi := g.cross n
      rw [inner_sub_right] at hi
      linarith
    rw [e] at h
    rw [primal,dual,sum_range_succ,sum_range_succ]
    unfold primal dual at ih
    linarith

end Grid
end Multi.Rare
#print axioms Multi.Rare.dual_step
#print axioms Multi.Rare.refund
#print axioms Multi.Rare.Grid.predict
#print axioms Multi.Rare.Grid.reciprocal
#print axioms Multi.Rare.Grid.weighted
