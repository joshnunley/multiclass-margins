import Pursuit.RankSeed
/-! Rotate every ranked mark by an independent uniform circle element.
Conditioning on the rotations preserves the cloud law. Conditioning on
the cloud gives fresh independent marks, with all logs unchanged. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Cascade.Rank
variable {A : Type} [MeasurableSpace A]
abbrev seq (κ : Measure A) [IsProbabilityMeasure κ] :=
  Measure.infinitePi (fun _ : ℕ => κ)
def unpack (z : Cloud A) := (logs z,fun i => (z i).1)

theorem unpack_meas : Measurable (unpack (A:=A)) :=
  (measurable_pi_lambda _ fun i => (measurable_pi_apply i).snd).prodMk
    (measurable_pi_lambda _ fun i => (measurable_pi_apply i).fst)

abbrev Rot := ℕ → Circle
def turn (r : Rot) (x : Cloud Circle) := action (fun i y => y + r i) x
def random (z : Rot × Cloud Circle) := turn z.1 z.2

theorem random_meas : Measurable random := by unfold random turn action; fun_prop

variable {s : ℝ} {μ : Measure (Cloud Circle)} [IsProbabilityMeasure μ]

theorem same (hs : 0 < s) (hp : Process s Haar μ) :
    MeasurePreserving random ((seq Haar).prod μ) μ := by
  have a (r : Rot) : μ.map (turn r) = μ :=
    (action_mp hs hp (fun i => measurePreserving_add_right Haar (r i))).map_eq
  have e := (MeasurePreserving.id (seq Haar)).skew_product (g:=turn)
    random_meas (Eventually.of_forall a)
  have p : MeasurePreserving Prod.snd ((seq Haar).prod μ) μ :=
    ⟨measurable_snd,by rw [Measure.map_snd_prod,measure_univ,one_smul]⟩
  exact p.comp e

def spinAll (x : Cloud Circle) (r : Rot) (i : ℕ) := (x i).1 + r i

theorem uniform (x : Cloud Circle) : (seq Haar).map (spinAll x) = seq Haar := by
  have h := Measure.infinitePi_map_pi (fun _ : ℕ => Haar) (f:=fun i y => (x i).1 + y)
    (fun i => (measurePreserving_add_left Haar (x i).1).measurable)
  simp_rw [(measurePreserving_add_left Haar _).map_eq] at h
  exact h

theorem fresh :
    MeasurePreserving (unpack ∘ random) ((seq Haar).prod μ) ((μ.map logs).prod (seq Haar)) := by
  have e : MeasurePreserving logs μ (μ.map logs) := ⟨unpack_meas.fst,rfl⟩
  have m : Measurable (Function.uncurry spinAll) := by unfold Function.uncurry spinAll; fun_prop
  exact (e.skew_product m (Eventually.of_forall uniform)).comp Measure.measurePreserving_swap

theorem separated (hs : 0 < s) (hp : Process s Haar μ) :
    MeasurePreserving unpack μ ((μ.map logs).prod (seq Haar)) := by
  refine ⟨unpack_meas,?_⟩
  have e := (fresh (μ:=μ)).map_eq
  rw [← Measure.map_map unpack_meas random_meas,(same hs hp).map_eq] at e
  exact e

end Projection.Cascade.Rank
#print axioms Projection.Cascade.Rank.same
#print axioms Projection.Cascade.Rank.fresh
#print axioms Projection.Cascade.Rank.separated
