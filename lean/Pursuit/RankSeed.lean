import Pursuit.RankAction
import Pursuit.SignCoins
import Mathlib.MeasureTheory.Group.AddCircle
/-! A single diffuse auxiliary mark space suffices for every standard
Borel probability mark law. The auxiliary Poisson process is an input. -/
open MeasureTheory ProbabilityTheory Set Filter
open scoped unitInterval
noncomputable section
namespace Projection.Cascade.Rank
abbrev Circle := AddCircle (1:ℝ)
abbrev Haar := (volume : Measure Circle)

def unit (z : Circle) : I := ⟨((AddCircle.equivIoc (1:ℝ) 0 z).val),by
  have h := (AddCircle.equivIoc (1:ℝ) 0 z).property
  exact ⟨h.1.le,by simpa using h.2⟩⟩

theorem unit_mp : MeasurePreserving unit Haar volume := by
  have g := AddCircle.measurePreserving_equivIoc (1:ℝ) (a:=0)
  have m : Measurable unit := (measurable_subtype_coe.comp g.measurable).subtype_mk
  refine ⟨m,(MeasurableEmbedding.subtype_coe (s:=I) measurableSet_Icc).map_injective ?_⟩
  have k := (MeasurableEmbedding.subtype_coe (s:=Ioc (0:ℝ) (0+1))
    measurableSet_Ioc).map_comap (volume : Measure ℝ)
  rw [Measure.map_map measurable_subtype_coe m,unitInterval.measurePreserving_coe.map_eq]
  change Haar.map (Subtype.val ∘ AddCircle.equivIoc (1:ℝ) 0) = _
  rw [← Measure.map_map measurable_subtype_coe g.measurable,g.map_eq,k,Subtype.range_coe,
    zero_add,restrict_Ioc_eq_restrict_Icc]

instance haarProb : IsProbabilityMeasure Haar := by
  constructor
  simp [Haar,Circle]

theorem realizes {A : Type} [MeasurableSpace A] [StandardBorelSpace A] [Nonempty A]
    (κ : Measure A) [IsProbabilityMeasure κ] : ∃ g : Circle → A, MeasurePreserving g Haar κ := by
  obtain ⟨g,mg,p⟩ := (Kernel.const Unit κ).exists_measurable_map_eq_unitInterval
  have a : MeasurePreserving (g ()) volume κ :=
    ⟨mg.comp measurable_prodMk_left,by simpa using p ()⟩
  exact ⟨_,a.comp unit_mp⟩

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.unit_mp
#print axioms Projection.Cascade.Rank.realizes
