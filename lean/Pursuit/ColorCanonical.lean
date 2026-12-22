import Pursuit.ColorGrid
/-! Recover an intrinsic depth decoder and the positive grid
parameters for any tree made with the bounded constructors. -/
open MeasureTheory
noncomputable section
namespace Projection.Cascade
open Color
variable {P X A B J V : Type} [MeasurableSpace P] [MeasurableSpace X] [MeasurableSpace A]
    [MeasurableSpace B] [MeasurableSpace V] {s t c : ℝ} {ν : Measure V} [IsProbabilityMeasure ν]
    {d : Family P A B t} {w : J → B → ℝ} {f : J → (P × A) × V → ℝ}

def Sources : Prop := ∀ s : ℝ, 0 < s → s < 1 → Nonempty (Rank.Source s)

theorem Grown.schedule (g : Grown ν c d w f) (src : Sources) :
    ∃ ℓ n q, Agrees ν d w f ℓ f ∧
      Schedule (⟨t,d.bare,w,d.mass,ℓ⟩ : Shape B J) n q := by
  induction g with
  | tip r => exact ⟨_,_,_,agrees_tip ν r r.h,Schedule.tip (fun _ => 0)⟩
  | @node P A B X J _ _ _ _ _ _ _ _ _ _ _ s t d w f child h D ih =>
    obtain ⟨ℓ,n,q,e,v⟩ := ih
    let a : Shape B J := ⟨t,d.bare,w,d.mass,ℓ⟩
    let l : Layer a := ⟨s,h.pos,h.lt,(src s h.pos (h.lt.trans_le d.cap)).some,h.weights,h.unmarked⟩
    let q' : ℕ → ℝ := fun | 0 => s | j+1 => q j
    exact ⟨depth ℓ,n+1,q',e.node h D,Schedule.branch l rfl v⟩

end Projection.Cascade
#print axioms Projection.Cascade.Grown.schedule
