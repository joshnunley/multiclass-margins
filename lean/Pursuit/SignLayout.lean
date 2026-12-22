import Pursuit.SignClock
/-! Reindex the old replica seeds for a moment. Even the zero-replica
case fits a constant one-by-one padded panel. -/
open MeasureTheory Set Filter ProbabilityTheory
open scoped unitInterval Matrix.Norms.L2Operator Topology MatrixOrder
noncomputable section
namespace Projection.Clock.Sign
open Projection.Observation Projection.Ordered Projection.Replica

inductive Layout (α : Type) : ℕ → Type
  | empty : Layout α 0
  | use {n : ℕ} (e : Fin (n+1) ↪ α) : Layout α n

theorem reindex {α : Type} [Fintype α] {n : ℕ} (e : Fin n ↪ α) :
    MeasurePreserving (fun v i => v (e i)) (copies (volume : Measure I) α) (inputs n) := by
  have h := (iIndepFun_infinitePi (P:=fun _ : α => (volume : Measure I))
    (X:=fun _ w => w) (fun _ => measurable_id)).precomp e.injective
  have a := h.map_fun_eq_infinitePi_map (fun i => measurable_pi_apply (e i))
  simp only [Measure.infinitePi_map_eval] at a
  simp only [Measure.infinitePi_eq_pi] at a
  exact ⟨measurable_pi_lambda _ (fun i => measurable_pi_apply (e i)),a⟩

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace (Mat ι)]
    [BorelSpace (Mat ι)] [SecondCountableTopology (Mat ι)] {c : ℝ} (a : Tree c)
    (o : Old ι) (p : Block ι) {n : ℕ}

def fetch : {n : ℕ} → Layout α n → (a.B × (α → I)) → Panel ι n
  | _, .empty => fun _ _ => p
  | _, .use e => fun z => fill o p (a.matrix (z.1,fun j => z.2 (e j)))

theorem fetch_meas (l : Layout α n) : Measurable (fetch a o p l) := by
  cases l with
  | empty => exact measurable_const
  | use e =>
    exact (fill_meas o p).comp (a.meas.comp (measurable_fst.prodMk
      (measurable_pi_lambda _ fun j => (measurable_pi_apply (e j)).comp measurable_snd)))

variable [Fintype α]
theorem fetch_law (l : Layout α n) :
    (a.μ.prod (copies (volume : Measure I) α)).map (fetch a o p l) =
      (a.μ.prod (inputs (n+1))).map (fill o p ∘ a.matrix) := by
  cases l with
  | empty =>
    have e : (fill o p ∘ a.matrix (n:=1)) = fun _ _ => p := by
      funext _ z
      simp [fill,Subsingleton.elim z.1 z.2]
    simp only [fetch,e,Measure.map_const,measure_univ,one_smul]
  | use e =>
    have h := (MeasurePreserving.id a.μ).prod (reindex e)
    rw [← h.map_eq,Measure.map_map ((fill_meas o p).comp a.meas) h.measurable]
    rfl

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.reindex
#print axioms Projection.Clock.Sign.fetch_law
