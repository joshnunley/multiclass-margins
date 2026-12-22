import Pursuit.FieldLimit
/-! **The price of a step path.** For a path that is constant between the levels of a tree, the matrices
of the supporting pair are also constant there, and solve the inverse equation. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology Matrix.Norms.L2Operator MatrixOrder
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Ordered Projection.Observation Projection.Pressure Projection.Pressure.Direct
variable {r : Type} [Fintype r] [DecidableEq r]

/-- The inverse reverses the order. -/
theorem inv_diff_nonneg {C C' : Mat r} (h : C'.PosDef) (hd : 0 ≤ C - C') : 0 ≤ C'⁻¹ - C⁻¹ := by
  set Δ := C - C' with hΔ
  have hC : C.PosDef := by
    have : C = C' + Δ := by rw [hΔ, add_sub_cancel]
    rw [this]; exact h.add_posSemidef (nonneg_iff_posSemidef.mp hd)
  have a1 : C⁻¹ * C = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  have a2 : C * C⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hC.det_pos.ne')
  have b1 : C'⁻¹ * C' = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')
  have b2 : C' * C'⁻¹ = 1 := mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')
  have e1 : C'⁻¹ - C⁻¹ = C⁻¹ * Δ * C'⁻¹ := by rw [hΔ, Matrix.mul_sub, a1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, b2, Matrix.mul_one]
  have e2 : C'⁻¹ - C⁻¹ = C'⁻¹ * Δ * C⁻¹ := by rw [hΔ, Matrix.mul_sub, b1, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, a2, Matrix.mul_one]
  have s1 : (C⁻¹)ᴴ = C⁻¹ := hC.inv.isHermitian.eq
  have s2 : Δᴴ = Δ := (nonneg_iff_posSemidef.mp hd).isHermitian.eq
  have e : C'⁻¹ - C⁻¹ = (C⁻¹)ᴴ * Δ * C⁻¹ + (Δ * C⁻¹)ᴴ * C'⁻¹ * (Δ * C⁻¹) := by
    have f : C'⁻¹ = C⁻¹ + C'⁻¹ * Δ * C⁻¹ := by rw [← e2, add_sub_cancel]
    rw [conjTranspose_mul, s1, s2]
    calc C'⁻¹ - C⁻¹ = C⁻¹ * Δ * C'⁻¹ := e1
      _ = C⁻¹ * Δ * (C⁻¹ + C'⁻¹ * Δ * C⁻¹) := by rw [← f]
      _ = _ := by simp only [Matrix.mul_add, Matrix.mul_assoc]
  rw [e]
  exact nonneg_iff_posSemidef.mpr (((nonneg_iff_posSemidef.mp hd).conjTranspose_mul_mul_same _).add (h.inv.posSemidef.conjTranspose_mul_mul_same _))

variable {β : ℝ → Mat r} {k : ℕ} {s : Fin k → ℝ}

/-- The number of levels passed does not change just after a time. -/
theorem passed_right (s : Fin k → ℝ) (t : ℝ) : ∀ᶠ x in 𝓝[>] t, passed s x = passed s t := by
  have a : ∀ᶠ x in 𝓝[>] t, ∀ i, s i ≤ x ↔ s i ≤ t := by
    refine Filter.eventually_all.mpr fun i => ?_
    by_cases h : s i ≤ t
    · filter_upwards [self_mem_nhdsWithin] with x hx
      exact ⟨fun _ => h, fun _ => h.trans (le_of_lt hx)⟩
    · filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (not_le.mp h))] with x hx
      exact ⟨fun q => absurd hx (not_lt.mpr q), fun q => absurd q h⟩
  filter_upwards [a] with x hx
  simp only [passed, hx]

theorem passed_meas (s : Fin k → ℝ) : Measurable (passed s) := (passed_mono s).measurable

theorem Fits.right (h : Fits s β) : Right β := by
  intro t ht
  have e : ∀ᶠ x in 𝓝[>] t, β x = β t := by
    filter_upwards [passed_right s t, nhdsWithin_le_nhds (Iio_mem_nhds ht.2), self_mem_nhdsWithin] with x h1 h2 h3
    rw [h.eq x ⟨ht.1.trans (le_of_lt h3), h2⟩, h.eq t ht, round, round, h1]
  exact tendsto_const_nhds.congr' (e.mono fun x hx => hx.symm)

namespace Fits
variable (h : Fits s β) (hp : Path β) (b0 : 0 ≤ β 0) (mono : MonotoneOn β (Ico 0 1)) (top : (1 - β (code s k)).PosDef)

include h hp in
theorem res_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : C β x = 1 - head β 1 - Bp β 0 x := by
  have e : head β x + tail β x = head β 1 := Ordered.split hp.int hx
  rw [C, Bp, ← e]; abel

include h hp in
theorem res_step (i : Fin k) : C β (code s i) = C β (code s (i + 1)) + s i • (β (code s (i + 1)) - β (code s i)) := by
  rw [h.res_eq hp (Ico_subset_Icc_self (h.code_in _ i.2.le)), h.res_eq hp (Ico_subset_Icc_self (h.code_in _ i.2)), h.bp_step]; abel

include h hp in
theorem res_top : C β (code s k) = 1 - β (code s k) := by
  rw [h.res_eq hp (Ico_subset_Icc_self (h.code_in _ le_rfl)), h.bp_top]; abel

include h hp in
theorem res_round {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) : C β x = C β (code s (passed s x)) := by
  have c := h.code_in _ (passed_le s x)
  rw [h.res_eq hp (Ico_subset_Icc_self hx), h.res_eq hp (Ico_subset_Icc_self c), h.bp_round hx]; rfl

include h hp mono top in
theorem res_pos (d : ℕ) (hd : d ≤ k) : (C β (code s d)).PosDef := by
  obtain ⟨j, rfl⟩ : ∃ j, d = k - j := ⟨k - d, by omega⟩
  clear hd
  induction j with
  | zero => rw [Nat.sub_zero, h.res_top hp]; exact top
  | succ j ih =>
    by_cases hj : j < k
    · have e : k - (j + 1) + 1 = k - j := by omega
      have lt : k - (j + 1) < k := by omega
      have a := h.res_step hp ⟨k - (j + 1), lt⟩
      simp only [e] at a
      rw [a]
      have b := h.rise mono ⟨k - (j + 1), lt⟩
      simp only [e] at b
      exact ih.add_posSemidef ((nonneg_iff_posSemidef.mp b).smul (h.h0 _).le)
    · have e : k - (j + 1) = k - j := by omega
      rw [e]; exact ih

/-- The values of the price at the levels. -/
def fee (s : Fin k → ℝ) (β : ℝ → Mat r) : ℕ → Mat r
  | 0 => (C β 0)⁻¹ * β 0 * (C β 0)⁻¹
  | d + 1 => fee s β d + if hd : d < k then (s ⟨d, hd⟩)⁻¹ • ((C β (code s (d + 1)))⁻¹ - (C β (code s d))⁻¹) else 0

include h hp mono top in
theorem fee_step (d : ℕ) : 0 ≤ fee s β (d + 1) - fee s β d := by
  rw [fee, add_sub_cancel_left]
  split_ifs with hd
  · have a := h.res_step hp ⟨d, hd⟩
    have b := h.rise mono ⟨d, hd⟩
    refine smul_nonneg (inv_nonneg.mpr (h.h0 _).le) (inv_diff_nonneg (h.res_pos hp mono top _ hd) ?_)
    simp only at a b
    rw [a, add_sub_cancel_left]
    exact smul_nonneg (h.h0 _).le b
  · exact le_rfl

include h hp mono top in
theorem fee_mono : Monotone (fee s β) := monotone_nat_of_le_succ fun d => sub_nonneg.mp (h.fee_step hp mono top d)

include h hp b0 mono top in
theorem fee_nonneg (d : ℕ) : 0 ≤ fee s β d := by
  refine le_trans ?_ (h.fee_mono hp mono top (Nat.zero_le d))
  have p := h.res_pos hp mono top 0 (Nat.zero_le _)
  have q := (nonneg_iff_posSemidef.mp b0).conjTranspose_mul_mul_same (C β 0)⁻¹
  rw [show ((C β 0)⁻¹)ᴴ = (C β 0)⁻¹ from p.inv.isHermitian.eq] at q
  exact nonneg_iff_posSemidef.mpr q

include h hp b0 mono top in
/-- **The supporting path of a step path.** -/
theorem exists_price : ∃ (a : ℝ → Mat r) (L : Mat r), Fits s a ∧ Monotone a ∧ (∀ x, 0 ≤ a x) ∧ (∃ K, ∀ x, ‖a x‖ ≤ K) ∧ Path a ∧ Right a ∧ L.PosDef ∧ Direct.Pair a β L := by
  have p (d : ℕ) (hd : d ≤ k) := h.res_pos hp mono top d hd
  let a : ℝ → Mat r := fun x => fee s β (passed s x)
  have f : Fits s a := ⟨h.h0, h.h1, h.hm, fun x _ => by
    change fee s β (passed s x) = fee s β (passed s (round s x))
    rw [round, passed_code h.h0 h.hm (passed_le s x)]⟩
  have am : Monotone a := fun x y hxy => h.fee_mono hp mono top (passed_mono s hxy)
  have a0 (x : ℝ) : 0 ≤ a x := h.fee_nonneg hp b0 mono top _
  have ak : ∃ K, ∀ x, ‖a x‖ ≤ K := by
    refine ⟨∑ d ∈ Finset.range (k + 1), ‖fee s β d‖, fun x => ?_⟩
    exact Finset.single_le_sum (f := fun d => ‖fee s β d‖) (fun _ _ => norm_nonneg _) (Finset.mem_range.mpr (Nat.lt_succ_of_le (passed_le s x)))
  have ap : Path a := by
    refine ⟨?_, ?_⟩
    · have c : StronglyMeasurable (fee s β) := StronglyMeasurable.of_discrete
      exact c.comp_measurable (passed_meas s)
    · obtain ⟨K, hK⟩ := ak
      exact ⟨K, (norm_nonneg _).trans (hK 0), fun x _ => hK x⟩
  have z0 : passed s 0 = 0 := passed_code h.h0 h.hm (Nat.zero_le k)
  have ac (d : ℕ) (hd : d ≤ k) : a (code s d) = fee s β d := by
    change fee s β (passed s (code s d)) = _
    rw [passed_code h.h0 h.hm hd]
  set L : Mat r := (C β 0)⁻¹ with hL
  have Lp : L.PosDef := (p 0 (Nat.zero_le _)).inv
  have lev (d : ℕ) (hd : d ≤ k) : Bp a L (code s d) = (C β (code s d))⁻¹ := by
    induction d with
    | zero => rw [show code s 0 = 0 from rfl, bp_zero]
    | succ d ih =>
      have e := f.bp_step (L := L) ⟨d, hd⟩
      simp only at e
      rw [e, ih (by omega), ac _ hd, ac _ (by omega), fee, dif_pos (show d < k from hd), add_sub_cancel_left, smul_smul, mul_inv_cancel₀ (h.h0 _).ne', one_smul, add_sub_cancel]
  refine ⟨a, L, f, am, a0, ak, ap, f.right, Lp, ⟨ap, hp, f.right, h.right, am.monotoneOn _, b0, Lp, ?_, fun x hx => ?_⟩⟩
  · have c := p 0 (Nat.zero_le _)
    have u : IsUnit (C β 0).det := isUnit_iff_ne_zero.mpr c.det_pos.ne'
    have i : L⁻¹ = C β 0 := inv_eq_left_inv (mul_nonsing_inv _ u)
    have e : a 0 = (C β 0)⁻¹ * β 0 * (C β 0)⁻¹ := by
      change fee s β (passed s 0) = _
      rw [z0]; rfl
    rw [i, e, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, nonsing_inv_mul _ u, Matrix.mul_one, ← Matrix.mul_assoc, mul_nonsing_inv _ u, Matrix.one_mul]
  · have c := p _ (passed_le s x)
    rw [h.res_round hp hx]
    refine ⟨c, ?_⟩
    change Bp a L x * _ = 1
    rw [f.bp_round hx, round, lev _ (passed_le s x)]
    exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr c.det_pos.ne')
end Fits
end Projection.Gibbs
#print axioms Projection.Gibbs.inv_diff_nonneg
#print axioms Projection.Gibbs.Fits.exists_price
