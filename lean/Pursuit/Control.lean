import Pursuit.Merge
import Pursuit.Quad
/-! Predictable controls against the recursion of logarithmic means. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Law

section Swap
variable {Ω : Type*} {G : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {A E : Type*} [MeasurableSpace A] [MeasurableSpace E]

theorem law_prod (hG : G ≤ mΩ) {Z : Ω → A} (hZ : Measurable[G] Z) {g : Ω → E} (hg : Measurable g)
    (hi : Indep (MeasurableSpace.comap g inferInstance) G μ) :
    μ.map (fun ω => (Z ω, g ω)) = (μ.map Z).prod (μ.map g) := by
  have h1 : IndepFun Z g μ := by
    rw [IndepFun_iff_Indep]
    exact indep_of_indep_of_le_left hi.symm hZ.comap_le
  exact (indepFun_iff_map_prod_eq_prod_map_map (hZ.mono hG le_rfl).aemeasurable hg.aemeasurable).mp h1

theorem sum_meas {r : ℕ} (s : Finset ℕ) (f : ℕ → Ω → Ev r) (h : ∀ i ∈ s, Measurable[G] (f i)) :
    Measurable[G] (fun ω => ∑ i ∈ s, f i ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem sub_meas {r : ℕ} {f h : Ω → Ev r} (hf : Measurable[G] f) (hh : Measurable[G] h) : Measurable[G] (f - h) := hf.sub hh

/-- Fresh noise may be averaged first. -/
theorem fresh (hG : G ≤ mΩ) {Z : Ω → A} (hZ : Measurable[G] Z) {g : Ω → E} (hg : Measurable g)
    (hi : Indep (MeasurableSpace.comap g inferInstance) G μ) {γ : Measure E} [IsProbabilityMeasure γ] (hl : μ.map g = γ)
    {Ψ : A × E → ℝ} (hΨ : Bdd Ψ) : ∫ ω, Ψ (Z ω, g ω) ∂μ = ∫ ω, ∫ x, Ψ (Z ω, x) ∂γ ∂μ := by
  have hZ' : Measurable Z := hZ.mono hG le_rfl
  have : IsProbabilityMeasure (μ.map Z) := Measure.isProbabilityMeasure_map hZ'.aemeasurable
  have h1 : ∫ p, Ψ p ∂(μ.map fun ω => (Z ω, g ω)) = ∫ ω, Ψ (Z ω, g ω) ∂μ :=
    integral_map (hZ'.prodMk hg).aemeasurable hΨ.1.aestronglyMeasurable
  have h2 : ∫ z, ∫ x, Ψ (z, x) ∂γ ∂(μ.map Z) = ∫ ω, ∫ x, Ψ (Z ω, x) ∂γ ∂μ :=
    integral_map (f := fun z => ∫ x, Ψ (z, x) ∂γ) hZ'.aemeasurable
      (hΨ.1.stronglyMeasurable.integral_prod_right' (ν := γ)).aestronglyMeasurable
  rw [← h1, ← h2, law_prod hG hZ hg hi, hl]
  exact integral_prod _ (hΨ.int (γ := (μ.map Z).prod γ))
end Swap

variable {r : ℕ} {Ω : Type*} [mΩ : MeasurableSpace Ω]

/-- Independent Gaussian increments with predictable controls. -/
structure Drive (μ : Measure Ω) (G : ℕ → MeasurableSpace Ω) (N : ℕ) (l : ℕ → ℝ) (b : ℕ → Mt r)
    (g v : ℕ → Ω → Ev r) : Prop where
  mono : Monotone G
  le : ∀ k, G k ≤ mΩ
  nonneg : ∀ k, 0 ≤ l k
  psd : ∀ k, (b k).PosSemidef
  gm : ∀ k < N, Measurable[G (k + 1)] (g k)
  gl : ∀ k < N, μ.map (g k) = gau (b k)
  gi : ∀ k < N, Indep (MeasurableSpace.comap (g k) inferInstance) (G k) μ
  vm : ∀ k < N, Measurable[G k] (v k)
  vL : ∀ k < N, MemLp (v k) 2 μ

/-- The position after `k` steps. -/
def spot (l : ℕ → ℝ) (b : ℕ → Mt r) (g v : ℕ → Ω → Ev r) (k : ℕ) (ω : Ω) : Ev r :=
  ∑ i ∈ Finset.range k, (g i ω + l i • act (b i) (v i ω))

variable {μ : Measure Ω} [IsProbabilityMeasure μ] {G : ℕ → MeasurableSpace Ω} {N : ℕ} {l : ℕ → ℝ} {b : ℕ → Mt r}
  {g v : ℕ → Ω → Ev r} {Θ : Type*} [MeasurableSpace Θ] {θ : Ω → Θ} {L B : ℝ}

theorem Drive.spot_meas (h : Drive μ G N l b g v) {k : ℕ} (hk : k ≤ N) : Measurable[G k] (spot l b g v k) := by
  refine sum_meas _ (fun i ω => g i ω + l i • act (b i) (v i ω)) fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have h1 : Measurable[G k] (g i) := (h.gm i (hi'.trans_le hk)).mono (h.mono hi') le_rfl
  have h2 : Measurable[G k] (v i) := (h.vm i (hi'.trans_le hk)).mono (h.mono hi'.le) le_rfl
  have h3 : Measurable fun x : Ev r => l i • act (b i) x := ((act (b i)).continuous.const_smul (l i)).measurable
  exact h1.add (h3.comp h2)

theorem spot_succ (k : ℕ) (ω : Ω) :
    spot l b g v (k + 1) ω = spot l b g v k ω + (g k ω + l k • act (b k) (v k ω)) := Finset.sum_range_succ _ _

/-- One step averaged over the fresh increment. -/
theorem Drive.average (h : Drive μ G N l b g v) (hθ : Measurable[G 0] θ) {k : ℕ} (hk : k < N) {φ : Θ → Ev r → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (ht : ∀ t, Tame L B (φ t)) :
    ∫ ω, φ (θ ω) (spot l b g v (k + 1) ω) ∂μ =
      ∫ ω, ∫ x, φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω))) ∂(gau (b k)) ∂μ := by
  have hc : Continuous fun x : Ev r => l k • act (b k) x := (act (b k)).continuous.const_smul (l k)
  have hZ : Measurable[G k] fun ω => (θ ω, spot l b g v k ω, v k ω) := by
    refine Measurable.prodMk (hθ.mono (h.mono (Nat.zero_le k)) le_rfl) (Measurable.prodMk (h.spot_meas hk.le) (h.vm k hk))
  have h1 := fresh (h.le k) hZ ((h.gm k hk).mono (h.le _) le_rfl) (h.gi k hk) (h.gl k hk)
    (Ψ := fun p : (Θ × Ev r × Ev r) × Ev r => φ p.1.1 (p.1.2.1 + (p.2 + l k • act (b k) p.1.2.2)))
    ⟨hφ.comp (f := fun p : (Θ × Ev r × Ev r) × Ev r => (p.1.1, p.1.2.1 + (p.2 + l k • act (b k) p.1.2.2)))
      (by have := hc.measurable; fun_prop), B, fun p => (ht _).bdd _⟩
  simp_rw [spot_succ]
  exact h1

theorem Drive.price_int (h : Drive μ G N l b g v) {k : ℕ} (hk : k < N) :
    Integrable (fun ω => ⟪v k ω, act (b k) (v k ω)⟫) μ := ip_int (h.vL k hk) (MemLp.act' (h.vL k hk) _)

theorem Drive.step_le (h : Drive μ G N l b g v) (hθ : Measurable[G 0] θ) {k : ℕ} (hk : k < N) {φ : Θ → Ev r → ℝ}
    (hφ : Measurable (Function.uncurry φ)) (ht : ∀ t, Tame L B (φ t)) :
    ∫ ω, φ (θ ω) (spot l b g v (k + 1) ω) ∂μ - l k / 2 * ∫ ω, ⟪v k ω, act (b k) (v k ω)⟫ ∂μ ≤
      ∫ ω, lm (l k) (gau (b k)) (fun x => φ (θ ω) (spot l b g v k ω + x)) ∂μ := by
  have hθ' : Measurable θ := hθ.mono (h.le 0) le_rfl
  have hs' : Measurable (spot l b g v k) := (h.spot_meas hk.le).mono (h.le k) le_rfl
  have hv' : Measurable (v k) := (h.vm k hk).mono (h.le k) le_rfl
  have hc : Continuous fun x : Ev r => l k • act (b k) x := (act (b k)).continuous.const_smul (l k)
  have i1 : Bdd fun ω => ∫ x, φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω))) ∂(gau (b k)) := by
    refine ⟨?_, B, fun ω => ?_⟩
    · have : Measurable (Function.uncurry fun (ω : Ω) (x : Ev r) => φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω)))) :=
        hφ.comp (f := fun p : Ω × Ev r => (θ p.1, spot l b g v k p.1 + (p.2 + l k • act (b k) (v k p.1))))
          (by have := hc.measurable; fun_prop)
      exact (this.stronglyMeasurable.integral_prod_right (ν := gau (b k))).measurable
    · have h1 (x : Ev r) : ‖φ (θ ω) (spot l b g v k ω + (x + l k • act (b k) (v k ω)))‖ ≤ B := by
        rw [Real.norm_eq_abs]; exact (ht _).bdd _
      have h2 := norm_integral_le_of_norm_le_const (μ := gau (b k)) (Eventually.of_forall h1)
      simpa using h2
  have i2 : Bdd fun ω => lm (l k) (gau (b k)) fun x => φ (θ ω) (spot l b g v k ω + x) :=
    ⟨lm_meas (γ := gau (b k)) (hφ.comp (f := fun p : Ω × Ev r => (θ p.1, spot l b g v k p.1 + p.2)) (by fun_prop)), B,
      fun ω => lm_bound (h.nonneg k) ((ht _).bdd_shift _) fun _ => (ht _).bdd _⟩
  rw [h.average hθ hk hφ ht, ← integral_const_mul, ← integral_sub i1.int ((h.price_int hk).const_mul _)]
  refine integral_mono (i1.int.sub ((h.price_int hk).const_mul _)) i2.int fun ω => ?_
  exact lm_drift (h.nonneg k) (h.psd k) ((ht (θ ω)).bdd_shift _) (v k ω)

/-- **Controls stay below the recursion.** -/
theorem Drive.le_chain (h : Drive μ G N l b g v) (hθ : Measurable[G 0] θ) {f : Θ → Ev r → ℝ}
    (hf : Measurable (Function.uncurry f)) (ht : ∀ t, Tame L B (f t)) : ∀ c k, k + c ≤ N →
      ∫ ω, f (θ ω) (spot l b g v (k + c) ω) ∂μ - ∑ i ∈ Finset.Ico k (k + c), l i / 2 * ∫ ω, ⟪v i ω, act (b i) (v i ω)⟫ ∂μ ≤
        ∫ ω, chain ((List.range' k c).map fun i => (l i, gau (b i))) (f (θ ω)) (spot l b g v k ω) ∂μ := by
  intro c
  induction c with
  | zero => intro k _; simp [chain]
  | succ c ih =>
    intro k hk
    have hg : Good ((List.range' (k + 1) c).map fun i => (l i, gau (b i))) := by
      intro s hs
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hs
      exact ⟨h.nonneg j, inferInstance⟩
    have h1 := ih (k + 1) (by omega)
    have h2 := h.step_le hθ (by omega : k < N) (chain_meas hf hg) fun t => chain_tame (ht t) hg
    rw [show k + (c + 1) = k + 1 + c by ring, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    rw [List.range'_succ, List.map_cons]
    simp only [chain]
    linarith
end Projection.Law
#print axioms Projection.Law.Drive.le_chain
