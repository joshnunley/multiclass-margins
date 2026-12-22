import Pursuit.Trimming
import Mathlib.Analysis.CStarAlgebra.Matrix
/-! The trimming lemma for orthonormal frames and a Gaussian matrix, in the
notation of the paper. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped ENNReal Topology
noncomputable section
namespace Projection.Law
variable {r : ℕ}

/-- The law of an `n × d` matrix with independent standard normal entries. -/
abbrev gaussMatrix (n d : ℕ) : Measure (Fin n → Fin d → ℝ) :=
  Measure.pi fun _ => Measure.pi fun _ => gaussianReal 0 1

/-- The map `x ↦ Uᵀ x`. -/
def proj {d : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  (Matrix.toEuclideanLin Uᵀ).toContinuousLinearMap

theorem proj_apply {d : ℕ} (U : Matrix (Fin d) (Fin r) ℝ) (x : Fin d → ℝ) :
    proj U (toLp 2 x) = toLp 2 (Uᵀ *ᵥ x) := rfl

theorem proj_norm {d : ℕ} {U : Matrix (Fin d) (Fin r) ℝ} (h : Uᵀ * U = 1) : ‖proj U‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
  rw [one_mul]
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  obtain ⟨x, rfl⟩ := (toLp_surjective 2 x)
  rw [proj_apply, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  set y := Uᵀ *ᵥ x with hy
  have h₀ : 0 ≤ (x - U *ᵥ y) ⬝ᵥ (x - U *ᵥ y) := by
    simp only [dotProduct]; exact Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h₁ : x ⬝ᵥ U *ᵥ y = y ⬝ᵥ y := by rw [dotProduct_mulVec, ← mulVec_transpose]
  have h₂ : (U *ᵥ y) ⬝ᵥ (U *ᵥ y) = y ⬝ᵥ y := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec, h, one_mulVec]
  rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm (U *ᵥ y) x, h₁, h₂] at h₀
  have e (m : ℕ) (z : Fin m → ℝ) : ∑ i, (toLp 2 z : EuclideanSpace ℝ (Fin m)) i ^ 2 = z ⬝ᵥ z := by
    simp [dotProduct, sq]
  rw [e, e]
  linarith

variable {Θ : Type*} [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ] [FiniteDimensional ℝ Θ]
  [MeasurableSpace Θ] [BorelSpace Θ]

/-- Joint sample `(θ i, Uᵀ X i)`. -/
def sample {n d : ℕ} (θ : Fin n → Θ) (U : Matrix (Fin d) (Fin r) ℝ) (X : Fin n → Fin d → ℝ) (i : Fin n) :
    WithLp 2 (Θ × EuclideanSpace ℝ (Fin r)) := toLp 2 (θ i, toLp 2 (Uᵀ *ᵥ X i))

/-- **Trimming lemma for frames.** `ν` is a law on `Θ × ℝʳ` with finite second
moment. If for every weak neighbourhood of `ν` some frame puts the joint
empirical law there with probability tending to one, then the smallest
quadratic Wasserstein error over frames tends to zero almost surely. -/
theorem trimming_frames {n d : ℕ → ℕ} {c : ℝ} (hc : 0 < c) (hn : ∀ᶠ k : ℕ in atTop, c * k ≤ n k)
    {θ : ∀ k, Fin (n k) → Θ} {ρ : Measure Θ} (hρ : ∫⁻ y, edist y 0 ^ 2 ∂ρ ≠ ⊤)
    (hθ : Tendsto (fun k => W2 (emp (θ k)) ρ) atTop (𝓝 0))
    {ν : ProbabilityMeasure (WithLp 2 (Θ × EuclideanSpace ℝ (Fin r)))}
    (hν : ∫⁻ y, edist y 0 ^ 2 ∂(ν : Measure (WithLp 2 (Θ × EuclideanSpace ℝ (Fin r)))) ≠ ⊤)
    (hfit : ∀ N ∈ 𝓝 ν, Tendsto (fun k => gaussMatrix (n k) (d k)
      {X | ∃ U : Matrix (Fin (d k)) (Fin r) ℝ, Uᵀ * U = 1 ∧ ∃ P ∈ N,
        (P : Measure (WithLp 2 (Θ × EuclideanSpace ℝ (Fin r)))) = emp (sample (θ k) U X)}) atTop (𝓝 1))
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : ∀ k, Ω → Fin (n k) → Fin (d k) → ℝ}
    (hX : ∀ k, AEMeasurable (X k) μ) (hlaw : ∀ k, μ.map (X k) = gaussMatrix (n k) (d k)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => ⨅ (U : Matrix (Fin (d k)) (Fin r) ℝ) (_ : Uᵀ * U = 1),
      W2 (emp (sample (θ k) U (X k ω))) (ν : Measure (WithLp 2 (Θ × EuclideanSpace ℝ (Fin r)))))
        atTop (𝓝 0) := by
  let 𝒬 (k : ℕ) : Set (EuclideanSpace ℝ (Fin (d k)) →L[ℝ] EuclideanSpace ℝ (Fin r)) :=
    proj '' {U | Uᵀ * U = 1}
  let Φ (k : ℕ) : (Fin (n k) → Fin (d k) → ℝ) ≃ᵐ (Fin (n k) → EuclideanSpace ℝ (Fin (d k))) :=
    MeasurableEquiv.piCongrRight fun _ => MeasurableEquiv.toLp 2 (Fin (d k) → ℝ)
  have hΦ (k) : (gaussMatrix (n k) (d k)).map (Φ k) = rows (Fin (n k)) (EuclideanSpace ℝ (Fin (d k))) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin (n k) => Measure.pi fun _ : Fin (d k) => gaussianReal 0 1)
      (f := fun _ x => (toLp 2 x : EuclideanSpace ℝ (Fin (d k))))
      (hμ := fun _ => by rw [map_pi_eq_stdGaussian]; infer_instance)
      (fun _ => (WithLp.measurable_toLp 2 _).aemeasurable)
    simp_rw [map_pi_eq_stdGaussian] at h
    exact h
  have hs (k) (U : Matrix (Fin (d k)) (Fin r) ℝ) (Y : Fin (n k) → Fin (d k) → ℝ) :
      fitted (θ k) (proj U) (Φ k Y) = sample (θ k) U Y := rfl
  have hw : WeaklyFitted θ 𝒬 ν := by
    intro N hN
    refine (hfit N hN).congr fun k => ?_
    rw [← hΦ, (Φ k).map_apply]
    congr 1
    ext Y
    simp only [mem_ofPred_eq, mem_preimage, 𝒬, exists_mem_image, hs]
  have h := trimming (X := fun k ω => Φ k (X k ω)) hc hn
    (fun k Q hQ => by obtain ⟨U, hU, rfl⟩ := hQ; exact proj_norm hU) hν hρ hθ hw
    (fun k => (Φ k).measurable.comp_aemeasurable (hX k)) (fun k => by
      rw [← hΦ, ← hlaw, AEMeasurable.map_map_of_aemeasurable (Φ k).measurable.aemeasurable (hX k)]
      rfl)
  filter_upwards [h] with ω hω
  refine hω.congr fun k => ?_
  simp only [fit, 𝒬, iInf_image, mem_ofPred_eq, hs]

end Projection.Law
#print axioms Projection.Law.proj_norm
#print axioms Projection.Law.trimming_frames
