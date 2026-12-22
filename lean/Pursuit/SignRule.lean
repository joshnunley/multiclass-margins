import Pursuit.SignTrial
/-! Derive, rather than assume, the one-edge insertion rules for the
bare tree from the bounded mark experiment. -/
open MeasureTheory Set Filter
noncomputable section
namespace Projection.Clock.Sign
variable {c x : ℝ} {a : Tree c} {ν : Measure ℝ}

theorem Level.rule {l : Level a x} (h : l.exchange (1 - ν.real (Ici x))) :
    tailRule (samples a.μ) a.array ν x := by
  intro n A hA i
  let B := panels a.array n ⁻¹' A
  let μ := samples a.μ
  have b := a.panels_meas n hA
  have k := l.derivative i h hA
  rw [l.nodes.pair i n b i.isLt.ne] at k
  have eq : (∑ j : Fin n, ∫ z, l.nodes.test i B z * l.nodes.val j z ∂μ.prod (signs 0)) =
      μ.real B + ∑ j : Fin n, if i = j then 0 else
        μ.real {w | w ∈ B ∧ x ≤ a.array w i j} := by
    have r : μ.real B = ∑ j : Fin n, if i = j then μ.real B else 0 := by simp
    rw [r,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    by_cases ij : i = j
    · subst j
      simp [l.nodes.diag i b,B,μ]
    simp only [if_neg ij,zero_add]
    exact l.nodes.pair _ _ b (fun e => ij (Fin.ext e))
  rw [eq] at k
  change _ - n * μ.real {w | panels a.array n w ∈ A ∧ x ≤ a.array w i n} =
    μ.real B * _ at k
  change (n:ℝ) * μ.real {w | panels a.array n w ∈ A ∧ x ≤ a.array w i n} =
    μ.real B * ν.real (Ici x) + ∑ j : Fin n, if i = j then 0 else
      μ.real {w | w ∈ B ∧ x ≤ a.array w i j}
  linarith only [k]

theorem always (h : ∀ i j, x ≤ a.d i j) (p : ν.real (Ici x) = 1) :
    tailRule (samples a.μ) a.array ν x := by
  intro n A _ i
  let b := (samples a.μ).real (panels a.array n ⁻¹' A)
  have e (j : ℕ) : {w | panels a.array n w ∈ A ∧ x ≤ a.array w i j} =
      panels a.array n ⁻¹' A := by ext w; simp [Tree.array,h]
  simp_rw [e,p,mul_one]
  have r : b + ∑ j : Fin n, (if i = j then 0 else b) = n * b := by
    have t : b = ∑ j : Fin n, if i = j then b else 0 := by simp
    conv => lhs; lhs; rw [t]
    rw [← Finset.sum_add_distrib]
    simp [show ∀ j : Fin n, (if i = j then b else 0) + (if i = j then 0 else b) = b
      from fun j => by split <;> simp]
  exact r.symm

theorem never (h : ∀ i j, a.d i j < x) (p : ν.real (Ici x) = 0) :
    tailRule (samples a.μ) a.array ν x := by
  intro n A _ i
  have e (j : ℕ) : {w | panels a.array n w ∈ A ∧ x ≤ a.array w i j} = ∅ := by
    ext w
    simp [Tree.array,fun u v => (h u v).not_ge]
  simp [e,p]

def Tree.experiments (a : Tree c) (ν : Measure ℝ) : Prop := ∀ x,
  ((∀ i j, x ≤ a.d i j) ∧ ν.real (Ici x) = 1) ∨
  ((∀ i j, a.d i j < x) ∧ ν.real (Ici x) = 0) ∨
  ∃ l : Level a x, l.exchange (1 - ν.real (Ici x))

theorem Tree.gg [IsProbabilityMeasure ν] (h : a.experiments ν) :
    GG (samples a.μ) a.array ν c := by
  apply tails_gg a.panels_meas (Eventually.of_forall a.similarity)
  intro x
  rcases h x with ⟨u,v⟩|⟨u,v⟩|⟨l,e⟩
  · exact always u v
  · exact never u v
  exact Level.rule e

end Projection.Clock.Sign
#print axioms Projection.Clock.Sign.Level.rule
#print axioms Projection.Clock.Sign.Tree.gg
