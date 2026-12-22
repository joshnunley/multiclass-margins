import Pursuit.ColorSchedule
/-! Left grid cells, including the last interval below one. The
quantity supplied to the sign recursion is the strict lower mass. -/
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
namespace Projection.Clock.Sign.Grid
open Projection.Cascade Projection.Cascade.Color Projection.Observation
variable {c : ℝ} {b : ℝ → ℝ} {m : Model c} {g : Grid m b} {n : ℕ}

structure Left (g : Grid m b) (n : ℕ) : Prop where
  shape : Schedule g.shape n (fun j => g.code (j+1))
  zero : g.code 0 = 0
  order : MonotoneOn g.code (Iic n)
  cell : ∀ r ∈ Ico (0:ℝ) 1, (∃ j ≤ n, b r = g.code j) ∧ b r ≤ r ∧
    ∀ j ≤ n, g.code j ≤ r → g.code j ≤ b r

theorem mass {x s : ℝ} (ms : Measurable b) (hs : s ∈ Ioo (0:ℝ) 1)
    (h : ∀ r ∈ Ico (0:ℝ) 1, x ≤ b r ↔ s ≤ r) :
    1 - (uniform.map b).real (Ici x) = s := by
  have e : b ⁻¹' Ici x =ᵐ[uniform] Ici s :=
    inside.mono fun r hr => propext (h r hr)
  rw [measureReal_def,Measure.map_apply ms measurableSet_Ici,measure_congr e,
    uniform,Measure.restrict_apply measurableSet_Ici,
    show Ici s ∩ Ioc (0:ℝ) 1 = Icc s 1 by
      ext r
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,hs.1.trans_le h.1,h.2⟩⟩,
    Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hs.2.le)]
  ring

theorem Left.correct (h : Left g n) : g.calibrated := by
  classical
  intro x
  have ht (i j) : g.depth i j ≤ n := h.shape.height i j
  have eq : (uniform.map b).real (Ici x) = uniform.real (b ⁻¹' Ici x) :=
    congrArg ENNReal.toReal (Measure.map_apply g.mono.measurable measurableSet_Ici)
  by_cases w : x ≤ g.code 0
  · refine Or.inl ⟨fun i j => w.trans (h.order (Nat.zero_le n) (ht i j) (Nat.zero_le _)),?_⟩
    have e : b ⁻¹' Ici x =ᵐ[uniform] univ := by
      filter_upwards [inside] with r hr
      exact propext (iff_true_intro (w.trans ((h.cell r hr).2.2 0 (Nat.zero_le _)
        (h.zero.trans_le hr.1))))
    rw [eq,measureReal_def,measure_congr e,measure_univ,ENNReal.toReal_one]
  by_cases q : ∃ j, j ≤ n ∧ x ≤ g.code j
  · let k := Nat.find q
    have hk : k ≤ n ∧ x ≤ g.code k := Nat.find_spec q
    have pos : 0 < k := Nat.pos_of_ne_zero (fun z => w (z ▸ hk.2))
    have test (j) (hj : j ≤ n) : k ≤ j ↔ x ≤ g.code j :=
      ⟨fun l => hk.2.trans (h.order hk.1 hj l),fun l => Nat.find_min' q ⟨hj,l⟩⟩
    obtain ⟨i,hi⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
    have a := h.shape.range.2 i (by omega)
    have t : 1 - (uniform.map b).real (Ici x) = g.code (i+1) := by
      apply mass g.mono.measurable a
      intro r hr
      obtain ⟨⟨j,hj,he⟩,le,hb⟩ := h.cell r hr
      rw [← hi]
      constructor
      · intro t
        rw [he] at t le
        exact (h.order hk.1 hj ((test j hj).mpr t)).trans le
      exact fun l => hk.2.trans (hb k hk.1 l)
    obtain ⟨u,d⟩ := h.shape.choose i (by omega)
    refine Or.inr (Or.inr ⟨k,u,?_,fun j l => test _ (ht j l)⟩)
    rw [hi,t]
    exact d
  push Not at q
  refine Or.inr (Or.inl ⟨fun i j => q _ (ht i j),?_⟩)
  have e : b ⁻¹' Ici x =ᵐ[uniform] (∅ : Set ℝ) := by
    filter_upwards [inside] with r hr
    obtain ⟨i,hi,d⟩ := (h.cell r hr).1
    exact propext (iff_false_intro (show ¬ x ≤ b r by rw [d]; exact (q i hi).not_ge))
  rw [eq,measureReal_def,measure_congr e,measure_empty,ENNReal.toReal_zero]

end Projection.Clock.Sign.Grid
#print axioms Projection.Clock.Sign.Grid.mass
#print axioms Projection.Clock.Sign.Grid.Left.correct
