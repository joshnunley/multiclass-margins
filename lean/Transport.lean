import Completion

/-! A quantitative truncation at M for mismatched labels and for
arbitrary small sets of data-dependent rows. -/
noncomputable section
namespace Multi.Transport
open MeasureTheory

def excess (M z : ℝ) := if M < z then z^2 else 0
def factor (M b : ℝ) := 2+4*(M^2+b^2)

structure Entry where
  err : ℝ
  mis : ℝ
  size : ℝ
  residual : ℝ
  y : ℝ
  selected : ℝ

namespace Entry
def cost (x : Entry) := x.err^2+x.mis

structure Valid (x : Entry) (b : ℝ) : Prop where
  norm : 0 ≤ x.size
  error : 0 ≤ x.err
  residual : 0 ≤ x.residual
  target : 0 ≤ x.y
  subset : x.selected=0 ∨ x.selected=1
  close : x.y ≤ x.err+x.residual+x.size
  labels : (x.mis=0 ∧ x.residual ≤ x.err) ∨
    (x.mis=1 ∧ x.residual ≤ x.err+x.size+b)

theorem pieces {z M : ℝ} (hz : 0 ≤ z) : 0 ≤ excess M z ∧ z^2 ≤ M^2+excess M z := by
  unfold excess
  split
  · exact ⟨sq_nonneg _,le_add_of_nonneg_left (sq_nonneg _)⟩
  · rename_i h
    exact ⟨le_rfl,by rw [add_zero]; exact pow_le_pow_left₀ hz (le_of_not_gt h) _⟩

variable {x : Entry} {b : ℝ}
theorem Valid.bound (h : x.Valid b) (M : ℝ) :
    x.residual^2 ≤ factor M b * x.cost + 4*excess M x.size := by
  obtain ⟨ht,hz⟩ := pieces (M:=M) h.norm
  have nn := mul_nonneg (add_nonneg (sq_nonneg M) (sq_nonneg b)) (sq_nonneg x.err)
  unfold cost factor
  rcases h.labels with ⟨e,m⟩|⟨e,m⟩
  · rw [e]
    linarith [pow_le_pow_left₀ h.residual m 2,sq_nonneg x.err]
  · rw [e]
    linarith [pow_le_pow_left₀ h.residual m 2,sq_nonneg (x.err-(x.size+b)),
      sq_nonneg (x.size-b)]

theorem Valid.rows (h : x.Valid b) (M : ℝ) :
    x.selected*x.y^2 ≤ 3*(1+factor M b)*x.cost + 15*excess M x.size +
          3*M^2*x.selected := by
  obtain ⟨ht,hz⟩ := pieces (M:=M) h.norm
  have he : x.err^2 ≤ x.cost := by
    unfold cost
    rcases h.labels with a|a <;> linarith [a.1]
  rcases h.subset with hs|hs
  · rw [hs]
    linarith [h.bound M,sq_nonneg x.residual,sq_nonneg x.err]
  · rw [hs]
    linarith [h.bound M,pow_le_pow_left₀ h.target h.close 2,sq_nonneg (x.err-x.residual),
      sq_nonneg (x.err-x.size),sq_nonneg (x.size-x.residual)]

end Entry
end Multi.Transport
#print axioms Multi.Transport.Entry.pieces
#print axioms Multi.Transport.Entry.Valid.bound
#print axioms Multi.Transport.Entry.Valid.rows
