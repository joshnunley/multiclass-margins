import Bands.BandCost
import Bands.HeightLimit
import Access.Theorems

/-! Laws outside the band are at a positive distance from the region of matrix products when `u²` is
below the height of the recursion. Every sequence of procedures with a total of `o(d)` columns then
fails with probability tending to one. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed W2 distW2 region outputs outputLaw)

lemma inside_le {a x y : ℝ} (hx : a ≤ |x|) : inside a y ≤ (x - y) ^ 2 := by
  have h1 : a - |y| ≤ |x - y| := by linarith [abs_sub_abs_le_abs_sub x y]
  have h2 : max (a - |y|) 0 ≤ |x - y| := max_le h1 (abs_nonneg _)
  rw [← sq_abs (x - y)]
  exact pow_le_pow_left₀ (le_max_right _ _) h2 2

lemma inside_nonneg (a x : ℝ) : 0 ≤ inside a x := sq_nonneg _

lemma inside_cont (a : ℝ) : Continuous (inside a) := by unfold inside; fun_prop

/-- A law near one outside the band is mostly outside. -/
lemma inside_small {a ε : ℝ} (hε : 0 < ε) {ν ν' : Measure (Fin 1 → ℝ)}
    (h : ∀ᵐ x ∂ν, a ≤ |x 0|) (hW : W2 ν ν' < ENNReal.ofReal ε) :
    ∫ x, inside a (x 0) ∂ν' ≤ ε ^ 2 := by
  have h1 : (⨅ γ ∈ {γ : Measure ((Fin 1 → ℝ) × (Fin 1 → ℝ)) |
      γ.map Prod.fst = ν ∧ γ.map Prod.snd = ν'},
      ∫⁻ p, ENNReal.ofReal ((p.1 - p.2) ⬝ᵥ (p.1 - p.2)) ∂γ) < ENNReal.ofReal (ε ^ 2) := by
    by_contra hc
    refine absurd hW (not_lt.2 ?_)
    have e : ENNReal.ofReal ε = (ENNReal.ofReal (ε ^ 2)) ^ (1 / 2 : ℝ) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg ε) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hε.le]
    rw [e, W2]
    exact ENNReal.rpow_le_rpow (not_lt.1 hc) (by norm_num)
  simp only [iInf_lt_iff] at h1
  obtain ⟨γ, ⟨g1, g2⟩, g3⟩ := h1
  have hc : Continuous fun x : Fin 1 → ℝ => inside a (x 0) :=
    (inside_cont a).comp (continuous_apply 0)
  have hfst : ∀ᵐ p ∂γ, a ≤ |p.1 0| := by
    rw [← g1] at h
    exact ae_of_ae_map measurable_fst.aemeasurable h
  rw [← g2, integral_map measurable_snd.aemeasurable hc.aestronglyMeasurable]
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => inside_nonneg _ _)
    (hc.comp continuous_snd).aestronglyMeasurable]
  refine ENNReal.toReal_le_of_le_ofReal (sq_nonneg ε) (le_trans (lintegral_mono_ae ?_) g3.le)
  filter_upwards [hfst] with p hp
  refine ENNReal.ofReal_le_ofReal ((inside_le hp).trans (le_of_eq ?_))
  simp [dotProduct, sq]

/-- **Laws outside the band are far from the region** when `u²` is below the height. -/
theorem region_far {a u : ℝ} (ha : 0 < a) (hu : u ^ 2 < peak (1 / a ^ 2)) :
    ∃ ε > 0, ∀ ν : Measure (Fin 1 → ℝ), IsProbabilityMeasure ν → (∀ᵐ x ∂ν, a ≤ |x 0|) →
      ENNReal.ofReal ε ≤ distW2 ν (region 1 u) := by
  have hT : 0 < 1 / a ^ 2 := by positivity
  have hne : {v | ∃ L, IsPrice (1 / a ^ 2) L ∧ v = answer L 0}.Nonempty :=
    ⟨_, _, constant_price hT, rfl⟩
  obtain ⟨_, ⟨L, hL, rfl⟩, h1⟩ := exists_lt_of_lt_csSup hne hu
  obtain ⟨q, hq, h2⟩ := answer_le ha hL
  set A := answer L 0 with hA
  have hu0 : 0 ≤ u ^ 2 := sq_nonneg u
  set δ := (A - u ^ 2) / (2 * (u ^ 2 + 1)) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  have h3 : (1 + δ) * u ^ 2 ≤ (A + u ^ 2) / 2 := by
    have : δ * (2 * (u ^ 2 + 1)) = A - u ^ 2 := by rw [hδ]; field_simp
    nlinarith
  set K := (1 + 1 / δ) * (q / a ^ 2) with hK
  have hK0 : 0 < K := by positivity
  set ε := √((A - u ^ 2) / (4 * K)) with hε
  have hε0 : 0 < ε := Real.sqrt_pos.2 (div_pos (by linarith) (by positivity))
  have hε2 : K * ε ^ 2 = (A - u ^ 2) / 4 := by
    rw [hε, Real.sq_sqrt (div_pos (by linarith) (by positivity)).le]; field_simp
  refine ⟨ε, hε0, fun ν hν hout => ?_⟩
  by_contra hc
  rw [region, Access.distW2_closure ν _ Access.outputs_prob, distW2, not_le] at hc
  simp only [iInf_lt_iff] at hc
  obtain ⟨_, ⟨J, S, D, hS, hD, rfl⟩, h4⟩ := hc
  have h5 := inside_small hε0 hout h4
  have hm : Measurable fun p : Input 1 J => ∑ j, p.2 j + u • D p := by
    have := hD.meas; fun_prop
  have hc' : Continuous fun x : Fin 1 → ℝ => inside a (x 0) :=
    (inside_cont a).comp (continuous_apply 0)
  rw [outputLaw, integral_map hm.aemeasurable hc'.aestronglyMeasurable] at h5
  have h6 := h2 J S D u δ hS hD hδ0
  have e : ∀ p : Input 1 J, (∑ j, p.2 j + u • D p) 0 = ∑ j, p.2 j 0 + u * D p 0 := fun p => by
    simp [Finset.sum_apply]
  simp_rw [e] at h5
  have h7 := mul_le_mul_of_nonneg_left h5 hK0.le
  linarith

/-- The rows of a matrix with one column are all outside the band. -/
def Clears {n : ℕ} (a : ℝ) (Y : Matrix (Fin n) (Fin 1) ℝ) : Prop := ∀ i, a ≤ |Y i 0|

lemma Clears.law {n : ℕ} {a : ℝ} {Y : Matrix (Fin n) (Fin 1) ℝ} (h : Clears a Y) :
    ∀ᵐ x ∂(Access.rowLaw Y), a ≤ |x 0| := by
  rw [Access.rowLaw, ae_map_iff (measurable_of_countable _).aemeasurable
    (measurableSet_le measurable_const (by fun_prop))]
  exact Eventually.of_forall h

/-- The laws of the rows of `A` approach the region at `u` in probability. For procedures with
matrix products this is `Access.products_confined`. The projection-access paper proves it for
noise-stable procedures and for adaptive scalar queries too. -/
def Confined {r : ℕ} {n : ℕ → ℕ} {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : ∀ k, Measure (Ω k)) (A : ∀ k, Ω k → Matrix (Fin (n k)) (Fin r) ℝ) (u : ℝ) : Prop :=
  ∀ ε > 0, Tendsto (fun k => μ k {x | ENNReal.ofReal ε ≤
    Access.distW2 (Access.rowLaw (A k x)) (region r u)}) atTop (𝓝 0)

/-- **No success above the capacity**, for every kind of search whose row laws approach the
region. -/
theorem confined_fail {a u : ℝ} (ha : 0 < a) (hu : u ^ 2 < peak (1 / a ^ 2)) {n : ℕ → ℕ}
    (hn : ∀ k, 0 < n k) {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)] {μ : ∀ k, Measure (Ω k)}
    {A : ∀ k, Ω k → Matrix (Fin (n k)) (Fin 1) ℝ} (hA : Confined μ A u) :
    Tendsto (fun k => μ k {x | Clears a (A k x)}) atTop (𝓝 0) := by
  obtain ⟨ε, hε, h1⟩ := region_far ha hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hA ε hε)
    (fun _ => bot_le) fun k => measure_mono fun x hx => ?_
  exact h1 _ (Access.rowLaw_prob (hn k) _) hx.law

/-- **No success above the capacity.** Procedures with a total of `o(d)` columns fail with
probability tending to one when the limit `u²` of `d / n` is below the height of the recursion. -/
theorem products_fail {a u : ℝ} (ha : 0 < a) (hu : u ^ 2 < peak (1 / a ^ 2)) {n d : ℕ → ℕ}
    (h : Access.Growing n d u) {m w : ℕ → ℕ}
    (hw : Tendsto (fun k => ((m k : ℝ) + 1) * (w k + 1) / d k) atTop (𝓝 0)) {Ω : ℕ → Type*}
    [∀ k, MeasurableSpace (Ω k)] (μ : ∀ k, Measure (Ω k)) [∀ k, IsProbabilityMeasure (μ k)]
    (P : ∀ k, Access.Procedure (Ω k) (n k) (d k) (w k) 1) :
    Tendsto (fun k => ((μ k).prod (Access.Exposure.gmat (Fin (n k)) (Fin (d k))))
      {x | Clears a (x.2 * (P k).output (m k) x.1 x.2)}) atTop (𝓝 0) := by
  exact confined_fail ha hu h.pos (Ω := fun k => Ω k × Matrix (Fin (n k)) (Fin (d k)) ℝ)
    (μ := fun k => (μ k).prod (Access.Exposure.gmat (Fin (n k)) (Fin (d k))))
    (A := fun k x => x.2 * (P k).output (m k) x.1 x.2)
    fun ε hε => Access.products_confined h hw μ P hε

end Band
