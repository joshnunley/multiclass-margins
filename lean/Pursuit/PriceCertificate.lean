import Pursuit.PriceEndpoint
open MeasureTheory Set Filter Matrix
open scoped Matrix.Norms.L2Operator MatrixOrder Topology
noncomputable section
namespace Projection.Ordered
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {a q : ℝ → Mat ι} {s : ℝ} {a₁ q₁ : Mat ι}

/-- The input required by the converse part of the matrix support lemma.
The price is computed from the paths, not chosen as an additional unknown. -/
def Price (a q : ℝ → Mat ι) (ℓ : Mat ι) : Prop :=
  ℓ.PosDef ∧ q 0 = ℓ⁻¹ * a 0 * ℓ⁻¹ ∧
    ∀ s ∈ Ico (0:ℝ) 1, (C q s).PosDef ∧
      (ℓ + s • a s - head a s) * C q s = 1

/-- Assumes the conditional three-replica identity almost everywhere, a
pointwise upper bound on q and the two left limits. Returns the root,
full inverse equation and endpoint in the conventions of spinsupport. -/
theorem price_certificate
    (ha : IntegrableOn a (Ioc 0 1)) (hq : IntegrableOn q (Ioc 0 1))
    (hp : IntegrableOn (pair a q) (Ioc 0 1)) (hra : Right a) (hrq : Right q)
    (ha₁ : Tendsto a (𝓝[<] 1) (𝓝 a₁)) (hq₁ : Tendsto q (𝓝[<] 1) (𝓝 q₁))
    (hb : ∀ t ∈ Ico (0:ℝ) 1, q t ≤ 1)
    (h : ∀ᵐ t ∂volume.restrict (Ioc (0:ℝ) 1), q t = response a q t) :
    Price a q (B a q 0) ∧ (1-q₁).PosDef ∧
    1 + a₁ - tail (pair a q) 0 = (1-q₁)⁻¹ := by
  obtain ⟨hp₁,hm⟩ := tangent_inverse ha hq hp hra hrq h
  have hpos (t) (ht : t ∈ Ico (0:ℝ) 1) :=
    pd_of_product (hp₁ t ht).1 (residual_nonneg ht hq hb)
  have he := endpoint ha hq ha₁ hq₁ hb (fun t ht => (hp₁ t ht).1)
  refine ⟨⟨(hpos 0 ⟨le_rfl,zero_lt_one⟩).2,hm,?_⟩,he.1,?_⟩
  · intro t ht
    refine ⟨(hpos t ht).1,?_⟩
    rw [←price_path ha ht q]
    exact (hp₁ t ht).1
  · rw [←he.2,D]
    abel

end Projection.Ordered
#print axioms Projection.Ordered.price_certificate
