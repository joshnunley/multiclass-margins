import Bands.Cut

/-! Procedures that see all of the data, and the projected rows of noise-stable procedures. -/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal Matrix.Norms.Frobenius
namespace Band
open Access Access.Exposure

/-- A sequence of measurable procedures that see all of the data and an independent seed, and
return a frame. -/
structure Search (n d : ℕ → ℕ) (r : ℕ) where
  /-- the space of the seed -/
  Ω : ℕ → Type
  [space : ∀ k, MeasurableSpace (Ω k)]
  /-- the law of the seed -/
  μ : ∀ k, Measure (Ω k)
  [prob : ∀ k, IsProbabilityMeasure (μ k)]
  /-- the returned frame -/
  run : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r
  meas : ∀ k, Measurable fun x : Ω k × Mat (n k) (d k) => run k x.1 x.2
  frame : ∀ k ω X, Frame (run k ω X)

attribute [instance] Search.space Search.prob

section search
variable {n d : ℕ → ℕ} {r : ℕ}

/-- The joint law of the seed and the data. -/
def Search.law (S : Search n d r) (k : ℕ) : Measure (S.Ω k × Mat (n k) (d k)) :=
  (S.μ k).prod (gmat (Fin (n k)) (Fin (d k)))

/-- The projected rows. -/
def Search.rows (S : Search n d r) (k : ℕ) (x : S.Ω k × Mat (n k) (d k)) : Mat (n k) r :=
  x.2 * S.run k x.1 x.2

/-- The row laws of the search approach `ν` in probability. -/
def Search.Approaches (S : Search n d r) (ν : Measure (Fin r → ℝ)) : Prop :=
  ∀ ε > 0, Tendsto (fun k => S.law k {x | ENNReal.ofReal ε ≤ W2 (rowLaw (S.rows k x)) ν})
    atTop (𝓝 0)

end search

section steady
variable {r : ℕ} {n d : ℕ → ℕ} {u : ℝ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
  {μ : ∀ k, Measure (Ω k)} [∀ k, IsProbabilityMeasure (μ k)]

lemma eventually_corr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ ∧ ρ < 1 := by
  have h1 : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), 0 < ρ := nhdsWithin_le_nhds (lt_mem_nhds one_pos)
  filter_upwards [h1, self_mem_nhdsWithin] with ρ h1 h2 using ⟨h1, h2⟩

/-- The projected rows of a stable frame are stable in mean square. -/
theorem rows_steady (hu : 0 < u) (h : Growing n d u)
    {Q : ∀ k, Ω k → Mat (n k) (d k) → Mat (d k) r} (hframe : ∀ k ω X, Frame (Q k ω X))
    (hQ : Steady μ Q fun _ => 1) :
    Steady μ (fun k ω X => X * Q k ω X) fun k => √(n k) := by
  obtain ⟨L, c, η, κ, hc, hcL, hη, hκ, hev⟩ := tame_event hu
  have hL : 0 < L := hc.trans_le hcL
  intro ε hε θ hθ
  have hθ2 : 0 < θ / 2 := ENNReal.div_pos hθ.ne' (by norm_num)
  have hbad := vanish_of_exp hu hκ h
    (B := fun n d => {X | ¬ Tame ((√n)⁻¹ • X) L c (η * n)}) hev
  have hdr : ∀ᶠ ρ in 𝓝[<] (1 : ℝ), drift ρ * L * √r < ε / 2 := by
    have h1 := (drift_tendsto.mul_const L).mul_const √r
    rw [zero_mul, zero_mul] at h1
    exact h1.eventually (gt_mem_nhds (by positivity))
  filter_upwards [hQ (ε / (2 * L)) (by positivity) _ hθ2, hdr, eventually_corr] with ρ h1 h2 hρ
  have hlim := hbad.add hbad
  rw [add_zero] at hlim
  filter_upwards [h1, (ENNReal.tendsto_nhds_zero.1 hlim) _ hθ2] with k k1 k2
  have hn' : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  have hsn : 0 < √(n k : ℝ) := Real.sqrt_pos.2 hn'
  have m1 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2)
      (trial μ n d k) _ := measurePreserving_snd
  have m2 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.1)
      (trial μ n d k) _ := measurePreserving_fst.comp m1
  have m3 : MeasurePreserving (fun x : Ω k × Mat (n k) (d k) × Mat (n k) (d k) => x.2.2)
      (trial μ n d k) _ := measurePreserving_snd.comp m1
  have key : {x | ε * √(n k) ≤ jolt (fun k ω X => X * Q k ω X) ρ k x} ⊆
      {x | ε / (2 * L) * 1 ≤ jolt Q ρ k x} ∪
      ((fun x => x.2.1) ⁻¹' {X | ¬ Tame ((√(n k))⁻¹ • X) L c (η * n k)} ∪
        (fun x => x.2.2) ⁻¹' {X | ¬ Tame ((√(n k))⁻¹ • X) L c (η * n k)}) := by
    intro x hx
    by_contra hno
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_ofPred_eq, not_or, not_not, not_le,
      mul_one] at hno hx
    obtain ⟨g1, g2, g3⟩ := hno
    set q := Q k x.1 x.2.1 with hq
    set q' := Q k x.1 (blur ρ x.2.1 x.2.2) with hq'
    have g1 : ‖q - q'‖ < ε / (2 * L) := g1
    have hx : ε * √(n k) ≤ ‖x.2.1 * q - blur ρ x.2.1 x.2.2 * q'‖ := hx
    set t := (√(n k : ℝ))⁻¹ with ht
    have h3 : t • (x.2.1 * q - blur ρ x.2.1 x.2.2 * q') =
        (t • x.2.1) * (q - q') + (t • x.2.1 - t • blur ρ x.2.1 x.2.2) * q' := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
        smul_sub]; abel
    have h4 : ‖t • (x.2.1 * q - blur ρ x.2.1 x.2.2 * q')‖ < ε := by
      rw [h3]
      refine (norm_add_le _ _).trans_lt ?_
      have h5 := g2.mul_le hL.le (q - q')
      have h6 := drift_mul hL.le hρ.2.le g2 g3 q'
      rw [frame_norm (hframe _ _ _)] at h6
      have h7 : L * ‖q - q'‖ < L * (ε / (2 * L)) := mul_lt_mul_of_pos_left g1 hL
      have h8 : L * (ε / (2 * L)) = ε / 2 := by field_simp
      linarith
    rw [norm_smul, ht, norm_inv, Real.norm_eq_abs, abs_of_pos hsn, inv_mul_lt_iff₀ hsn,
      mul_comm] at h4
    linarith
  refine (measure_mono key).trans ((measure_union_le _ _).trans ?_)
  rw [← ENNReal.add_halves θ]
  refine add_le_add k1 (le_trans ?_ k2)
  exact (measure_union_le _ _).trans (add_le_add (preserved_le m2 _) (preserved_le m3 _))

end steady

end Band
