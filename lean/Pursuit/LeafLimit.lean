import Pursuit.LeafValue
/-! The existence of the limiting channel value itself follows from
the old weak limits. Each side may use a different growing sequence. -/
open MeasureTheory Filter
open scoped Topology
noncomputable section
namespace Projection.Replica
variable {l u : ℝ} {a b : ℕ → System l u} {m : ℕ}
    {F : ∀ n, (a n).Test m} {G : ∀ n, (b n).Test m}

def Comparison.reindex {k : ℕ} (p : Comparison (a:=a) (b:=b) F G k)
    {i j : ℕ → ℕ} (hi : Tendsto i atTop atTop) (hj : Tendsto j atTop atTop) :
    Comparison (a:=a ∘ i) (b:=b ∘ j) (fun n => F (i n)) (fun n => G (j n)) k where
  c := p.c
  f := p.f
  left := fun n => p.left (i n)
  right := fun n => p.right (j n)
  weak := fun h hc => by
    obtain ⟨r,e,d⟩ := p.weak h hc
    exact ⟨r,e.comp hi,d.comp hj⟩

def Comparison.self {k : ℕ} (p : Comparison (a:=a) (b:=b) F G k) :
    Comparison (a:=b) (b:=b) G G k where
  c := p.c
  f := p.f
  left := p.right
  right := p.right
  weak := fun h hc => by
    obtain ⟨r,_,e⟩ := p.weak h hc
    exact ⟨r,e,e⟩

theorem exists_common_limit {X Y : ℕ → ℝ}
    (hb : ∀ i j : ℕ → ℕ, Tendsto i atTop atTop → Tendsto j atTop atTop →
      Tendsto (fun n => Y (i n) - Y (j n)) atTop (𝓝 0))
    (he : Tendsto (fun n => X n - Y n) atTop (𝓝 0)) :
    ∃ r, Tendsto X atTop (𝓝 r) ∧ Tendsto Y atTop (𝓝 r) := by
  have h : CauchySeq Y := by
    rw [Metric.cauchySeq_iff]
    by_contra! hn
    obtain ⟨ε,hε,h⟩ := hn
    choose i hi j hj h using h
    have ti : Tendsto i atTop atTop := tendsto_atTop_mono hi tendsto_id
    have tj : Tendsto j atTop atTop := tendsto_atTop_mono hj tendsto_id
    obtain ⟨n,e⟩ := (Metric.tendsto_nhds.mp (hb i j ti tj) ε hε).exists
    rw [Real.dist_eq,sub_zero,←Real.dist_eq] at e
    exact (h n).not_gt e
  obtain ⟨r,hr⟩ := cauchySeq_tendsto_of_complete h
  exact ⟨r,by simpa using he.add hr,hr⟩

theorem inserted_limit {B : ℝ} (hb : 0 < B)
    (hf : ∀ n, (a n).Control (F n) B) (hg : ∀ n, (b n).Control (G n) B)
    (p : ∀ k, Comparison (a:=a) (b:=b) F G k) :
    ∃ r, Tendsto (fun n => Gibbs (a n) (F n)) atTop (𝓝 r) ∧
      Tendsto (fun n => Gibbs (b n) (G n)) atTop (𝓝 r) :=
  exists_common_limit (fun i j hi hj => inserted (a:=b ∘ i) (b:=b ∘ j)
    (F:=fun n => G (i n)) (G:=fun n => G (j n))
    hb (fun n => hg (i n)) (fun n => hg (j n)) (fun k => (p k).self.reindex hi hj))
    (inserted hb hf hg p)

end Projection.Replica
namespace Projection.Cascade.Model
open Projection.Replica

theorem phi_limit {c : ℝ} {a : ℕ → System (Real.exp (-c)) (Real.exp c)}
    (v : ℕ → Model c)
    (h : ∀ k, Comparison (a:=a) (b:=fun n => (v n).system) (fun n => (a n).unitTest)
      (fun n => (v n).system.unitTest) k) :
    ∃ φ, Tendsto (fun n => logChange (a n)) atTop (𝓝 φ) ∧
      Tendsto (fun n => (v n).phi) atTop (𝓝 φ) := by
  simp_rw [← exact_value]
  exact exists_common_limit (fun i j hi hj =>
    log_insertion (a:=fun n => (v (i n)).system) (b:=fun n => (v (j n)).system)
      (fun k => (h k).self.reindex hi hj)) (log_insertion h)

end Projection.Cascade.Model
#print axioms Projection.Replica.exists_common_limit
#print axioms Projection.Replica.inserted_limit
#print axioms Projection.Cascade.Model.phi_limit
