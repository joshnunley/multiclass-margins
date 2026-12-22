import Bands.Energy

/-! Splitting the columns into a part for the starting procedure and reserved parts. -/

noncomputable section
open Filter Topology
namespace Band
open Access

section
variable {n d : ℕ → ℕ} {u : ℝ}

lemma growing_quot (h : Growing n d u) :
    Tendsto (fun k => (d k / n k : ℝ)) atTop (𝓝 (u ^ 2)) :=
  (h.ratio.pow 2).congr fun _ => Real.sq_sqrt (by positivity)

lemma growing_points (h : Growing n d u) (hu : 0 < u) :
    Tendsto (fun k => (n k : ℝ)) atTop atTop := by
  have hdl : Tendsto (fun k => (d k : ℝ) / (2 * u ^ 2)) atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp h.large).atTop_div_const (by positivity)
  refine tendsto_atTop_mono' _ ?_ hdl
  have hu2 : 0 < u ^ 2 := by positivity
  filter_upwards [(growing_quot h).eventually (ge_mem_nhds
    (show u ^ 2 < 2 * u ^ 2 by linarith))] with k hk
  have hn : (0 : ℝ) < n k := by exact_mod_cast h.pos k
  rw [div_le_iff₀ hn] at hk
  rw [div_le_iff₀ (by positivity)]; linarith

/-- A share `β` of the columns and `w` more columns are reserved. The rest has aspect ratio
`(1 - β) u²`. -/
theorem split_dims {u₀ β : ℝ} {r : ℕ} (hu₀ : 0 < u₀) (hu : 0 < u) (hβ : 0 < β)
    (hβu : (1 - β) * u ^ 2 = u₀ ^ 2) (h : Growing n d u) {w : ℕ → ℕ}
    (hw : Tendsto (fun k => (w k / n k : ℝ)) atTop (𝓝 0)) :
    Growing n (fun k => max r (d k - ⌊β * d k⌋₊ - w k)) u₀ ∧
      ∀ᶠ k in atTop, max r (d k - ⌊β * d k⌋₊ - w k) + ⌊β * d k⌋₊ + w k ≤ d k ∧
        β * u ^ 2 / 2 * n k ≤ ⌊β * d k⌋₊ := by
  have hn := growing_points h hu
  have hn0 : ∀ k, (0 : ℝ) < n k := fun k => by exact_mod_cast h.pos k
  have hinv : Tendsto (fun k => (1 / n k : ℝ)) atTop (𝓝 0) := hn.const_div_atTop 1
  have hq := growing_quot h
  have hD : Tendsto (fun k => (⌊β * d k⌋₊ / n k : ℝ)) atTop (𝓝 (β * u ^ 2)) := by
    have h1 : Tendsto (fun k => β * (d k / n k : ℝ)) atTop (𝓝 (β * u ^ 2)) := hq.const_mul β
    have h2 : Tendsto (fun k => β * (d k / n k : ℝ) - 1 / n k) atTop (𝓝 (β * u ^ 2)) := by
      simpa using h1.sub hinv
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h2 h1 (fun k => ?_) fun k => ?_
    · change β * (d k / n k : ℝ) - 1 / n k ≤ ⌊β * d k⌋₊ / n k
      rw [← mul_div_assoc, ← sub_div]
      have := Nat.lt_floor_add_one (β * d k)
      exact div_le_div_of_nonneg_right (by linarith) (hn0 k).le
    · change (⌊β * d k⌋₊ / n k : ℝ) ≤ β * (d k / n k : ℝ)
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_right (Nat.floor_le (by positivity)) (hn0 k).le
  have hrest : Tendsto (fun k => (d k / n k - ⌊β * d k⌋₊ / n k - w k / n k : ℝ)) atTop
      (𝓝 (u₀ ^ 2)) := by
    have := (hq.sub hD).sub hw
    rwa [show u ^ 2 - β * u ^ 2 - 0 = u₀ ^ 2 by rw [← hβu]; ring] at this
  have hu2 : 0 < u₀ ^ 2 := by positivity
  have hev : ∀ᶠ k in atTop, u₀ ^ 2 / 2 * n k ≤ (d k : ℝ) - ⌊β * d k⌋₊ - w k := by
    filter_upwards [hrest.eventually (le_mem_nhds (show u₀ ^ 2 / 2 < u₀ ^ 2 by linarith))]
      with k hk
    rwa [← sub_div, ← sub_div, le_div_iff₀ (hn0 k)] at hk
  have hrl : ∀ᶠ k in atTop, (r : ℝ) ≤ u₀ ^ 2 / 2 * n k :=
    (hn.const_mul_atTop (show 0 < u₀ ^ 2 / 2 by positivity)).eventually_ge_atTop _
  have hnat : ∀ᶠ k in atTop, r + ⌊β * d k⌋₊ + w k ≤ d k := by
    filter_upwards [hev, hrl] with k h1 h2
    have : (r : ℝ) + ⌊β * d k⌋₊ + w k ≤ d k := by linarith
    exact_mod_cast this
  have hcast : ∀ᶠ k in atTop, ((max r (d k - ⌊β * d k⌋₊ - w k) : ℕ) : ℝ) =
      (d k : ℝ) - ⌊β * d k⌋₊ - w k := by
    filter_upwards [hnat] with k hk
    rw [max_eq_right (by omega), Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  refine ⟨⟨h.pos, ?_, ?_⟩, ?_⟩
  · refine tendsto_natCast_atTop_iff.1 (tendsto_atTop_mono' _ ?_
      (hn.const_mul_atTop (show 0 < u₀ ^ 2 / 2 by positivity)))
    filter_upwards [hev, hcast] with k h1 h2
    rw [h2]; exact h1
  · have h1 := hrest.sqrt
    rw [Real.sqrt_sq hu₀.le] at h1
    refine h1.congr' ?_
    filter_upwards [hcast] with k h2
    rw [h2, sub_div, sub_div]
  · have hβu2 : 0 < β * u ^ 2 := by positivity
    filter_upwards [hnat, hD.eventually (le_mem_nhds
      (show β * u ^ 2 / 2 < β * u ^ 2 by linarith))] with k h1 h2
    refine ⟨by rw [max_eq_right (by omega)]; omega, ?_⟩
    rwa [le_div_iff₀ (hn0 k)] at h2

end

end Band
