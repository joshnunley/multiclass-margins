import Bands.Mixture
import Access.Theorems

/-! When `u²` is larger than the height of the recursion, the region contains laws arbitrarily close
to laws which avoid a strictly larger band. -/

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped Matrix ENNReal
namespace Band
open Access (Input inputs before Schedule Delayed Loose W2 outputs outputLaw)

variable {J : ℕ} {S : ℕ → Matrix (Fin 1) (Fin 1) ℝ}

/-- Increment `i`, zero after the last one. -/
def incr (J i : ℕ) (p : Input 1 J) : ℝ := if h : i < J then p.2 ⟨i, h⟩ 0 else 0

lemma incr_meas (i : ℕ) : Measurable (incr J i) :=
  (increment_meas i).mono (Access.before_le 1 J (i + 1)) le_rfl

lemma walk_split {j k : ℕ} (h : j ≤ k) (p : Input 1 J) :
    walk k p = walk j p + ∑ i ∈ Finset.Ico j k, incr J i p :=
  (Finset.sum_range_add_sum_Ico _ h).symm

lemma walk_before {j : ℕ} : Measurable[before 1 J j] (walk j : Input 1 J → ℝ) := by
  refine Finset.measurable_fun_sum _ fun i hi => ?_
  exact (increment_meas i).mono (Access.before_mono 1 J (Finset.mem_range.1 hi)) le_rfl

lemma coord_law (hS : Schedule J S) (i : Fin J) :
    (inputs J S).map (fun p => p.2 i 0) = gauss ((S (i + 1) - S i) 0 0) := by
  have h1 : MeasurePreserving (fun p : Input 1 J => p.2 i) (inputs J S)
      (Access.gauss (S (i + 1) - S i)) :=
    (measurePreserving_eval (fun j : Fin J => Access.gauss (S (j + 1) - S j)) i).comp
      measurePreserving_snd
  rw [← gauss_coord (hS.mono i i.2), ← h1.map_eq, Measure.map_map (by fun_prop) (by fun_prop)]
  rfl

lemma incr_memLp (hS : Schedule J S) (i : ℕ) : MemLp (incr J i) 2 (inputs J S) := by
  by_cases h : i < J
  · have h1 : MemLp (id : ℝ → ℝ) 2 ((inputs J S).map fun p => p.2 ⟨i, h⟩ 0) := by
      rw [coord_law hS]; exact memLp_id_gaussianReal 2
    have h2 := (memLp_map_measure_iff aestronglyMeasurable_id (by fun_prop)).1 h1
    have e : incr J i = id ∘ fun p : Input 1 J => p.2 ⟨i, h⟩ 0 := by
      funext p; simp [incr, h]
    rwa [e]
  · have e : incr J i = fun _ => 0 := by funext p; simp [incr, h]
    rw [e]; exact MemLp.zero

lemma walk_memLp (hS : Schedule J S) (k : ℕ) : MemLp (walk k) 2 (inputs J S) :=
  memLp_finsetSum _ fun i _ => incr_memLp hS i

/-- Mean square of a sum of increments. -/
lemma incr_sq (hS : Schedule J S) {j k : ℕ} (hk : k ≤ J) :
    ∫ p, (∑ i ∈ Finset.Ico j k, incr J i p) ^ 2 ∂(inputs J S) =
      ∑ i ∈ Finset.Ico j k, (S (i + 1) 0 0 - S i 0 0) := by
  have hlt : ∀ i ∈ Finset.Ico j k, i < J := fun i hi => (Finset.mem_Ico.1 hi).2.trans_le hk
  have h0 : ∀ i ∈ Finset.Ico j k, ∫ p, incr J i p ∂(inputs J S) = 0 := fun i hi => by
    have e : ∫ p, incr J i p ∂(inputs J S) =
        ∫ x, x ∂((inputs J S).map fun p => p.2 ⟨i, hlt i hi⟩ 0) := by
      rw [integral_map (by fun_prop) (by fun_prop)]
      exact integral_congr_ae (Eventually.of_forall fun p => by simp [incr, hlt i hi])
    rw [e, coord_law hS]; simp
  have hv : ∀ i ∈ Finset.Ico j k, Var[incr J i; inputs J S] = S (i + 1) 0 0 - S i 0 0 := by
    intro i hi
    have e : incr J i = fun p : Input 1 J => p.2 ⟨i, hlt i hi⟩ 0 := by
      funext p; simp [incr, hlt i hi]
    have h1 := variance_map (X := id) (Y := fun p : Input 1 J => p.2 ⟨i, hlt i hi⟩ 0)
      (μ := inputs J S) (by fun_prop) (by fun_prop)
    rw [coord_law hS] at h1
    rw [e]
    refine Eq.trans h1.symm ?_
    rw [variance_id_gaussianReal, Real.coe_toNNReal _ (hS.mono i (hlt i hi)).diag_nonneg,
      Matrix.sub_apply]
  have hind : (↑(Finset.Ico j k) : Set ℕ).Pairwise fun i l =>
      IndepFun (incr J i) (incr J l) (inputs J S) := by
    intro i hi l hl hil
    set Γ := Measure.pi fun j : Fin J => Access.gauss (S (j + 1) - S j) with hΓ
    have hc : Measurable fun x : Fin 1 → ℝ => x 0 := measurable_pi_apply 0
    have h1 : iIndepFun (fun (i : Fin J) (g : Fin J → Fin 1 → ℝ) => g i 0) Γ :=
      iIndepFun_pi (X := fun _ (x : Fin 1 → ℝ) => x 0) fun _ => hc.aemeasurable
    have h2 := h1.indepFun (i := ⟨i, hlt i hi⟩) (j := ⟨l, hlt l hl⟩) (by simpa using hil)
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at h2 ⊢
    intro s t hs ht
    have hp : MeasurePreserving (Prod.snd : Input 1 J → _) (inputs J S) Γ := measurePreserving_snd
    have e : ∀ {m : ℕ} (hm : m < J) (s : Set ℝ), incr J m ⁻¹' s =
        Prod.snd ⁻¹' ((fun g : Fin J → Fin 1 → ℝ => g ⟨m, hm⟩ 0) ⁻¹' s) := fun hm s => by
      ext p; simp [incr, hm]
    have ms : ∀ (m : Fin J) {s : Set ℝ}, MeasurableSet s →
        MeasurableSet ((fun g : Fin J → Fin 1 → ℝ => g m 0) ⁻¹' s) := fun m s hs =>
      (by fun_prop : Measurable fun g : Fin J → Fin 1 → ℝ => g m 0) hs
    rw [e (hlt i hi), e (hlt l hl), ← preimage_inter,
      hp.measure_preimage ((ms _ hs).inter (ms _ ht)).nullMeasurableSet,
      hp.measure_preimage (ms _ hs).nullMeasurableSet,
      hp.measure_preimage (ms _ ht).nullMeasurableSet]
    exact h2 s t hs ht
  have h2 := IndepFun.variance_sum (X := fun i => incr J i) (μ := inputs J S)
    (s := Finset.Ico j k) (fun i _ => incr_memLp hS i) hind
  rw [Finset.sum_congr rfl hv] at h2
  rw [← h2, variance_of_integral_eq_zero]
  · refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp [Finset.sum_apply]
  · exact (Finset.aemeasurable_sum _ fun i _ => (incr_meas i).aemeasurable)
  · simp only [Finset.sum_apply]
    rw [integral_finsetSum _ fun i _ => (incr_memLp hS i).integrable (by norm_num)]
    exact Finset.sum_eq_zero h0

/-! ### The grid schedule -/

/-- Equal steps, and a last step without increment. -/
def even (n j : ℕ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (if j ≤ n + 1 then (j : ℝ) / ((n : ℝ) + 1) else 1) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

lemma even_apply (n : ℕ) {j : ℕ} (hj : j ≤ n + 1) : even n j 0 0 = (j : ℝ) / ((n : ℝ) + 1) := by
  simp [even, hj]

lemma even_grid (n : ℕ) {j : ℕ} (hj : j ≤ n) :
    even n (j + 1) 0 0 - even n j 0 0 = 1 / ((n : ℝ) + 1) := by
  rw [even_apply n (by omega), even_apply n (by omega)]; push_cast; ring

lemma even_schedule (n : ℕ) : Schedule (n + 1 + 1) (even n) where
  zero := by simp [even]
  one := by simp [even]
  mono := fun j hj => by
    have hN : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    unfold even
    rw [← sub_smul]
    refine Matrix.PosSemidef.one.smul ?_
    by_cases h : j + 1 ≤ n + 1
    · rw [if_pos h, if_pos (by omega), ← sub_div]
      push_cast
      exact div_nonneg (by linarith) hN.le
    · obtain rfl : j = n + 1 := by omega
      rw [if_neg h, if_pos le_rfl]
      push_cast
      rw [div_self hN.ne', sub_self]

/-! ### Dilation -/

lemma dilate_sq {θ s u x y : ℝ} (hθ : 0 ≤ θ) (hs : 0 < s) (hu : θ + (1 + θ) * s = u) :
    (θ * x + (1 + θ) * y) ^ 2 ≤ u * (θ * x ^ 2 + (1 + θ) / s * y ^ 2) := by
  have h1 : u * (θ * x ^ 2 + (1 + θ) / s * y ^ 2) - (θ * x + (1 + θ) * y) ^ 2 =
      θ * (1 + θ) * (s * x - y) ^ 2 / s := by
    rw [← hu]; field_simp; ring
  have h2 : 0 ≤ θ * (1 + θ) * (s * x - y) ^ 2 / s := by positivity
  linarith

/-- A displacement on the grid schedule which leaves the band `(-a, a)`, and whose errors of
prediction exceed the remaining variance by at most `e`. -/
structure GridDisp (n : ℕ) (u a e : ℝ) (D : Input 1 (n + 1 + 1) → Fin 1 → ℝ) : Prop where
  meas : Measurable[before 1 (n + 1 + 1) (n + 1)] D
  sq : MemLp D 2 (inputs (n + 1 + 1) (even n))
  out : ∀ p, a ≤ |walk (n + 1) p + u * D p 0|
  total : ∫ p, D p 0 ^ 2 ∂(inputs (n + 1 + 1) (even n)) ≤ 1 + e
  delay : ∀ j ≤ n, ∫ p, (D p 0 - pred (n + 1 + 1) (even n) D j p) ^ 2
    ∂(inputs (n + 1 + 1) (even n)) ≤ 1 - (j : ℝ) / ((n : ℝ) + 1) + e

/-- **Displacements on every grid.** The case `θ = 0` is the band itself, and `θ > 0` dilates. -/
theorem grid_disp {a u θ s : ℝ} (ha : 0 < a) (hu0 : 0 < u) (hθ0 : 0 ≤ θ) (hs0 : 0 < s)
    (hbs : least a ≤ s ^ 2) (hθu : θ + (1 + θ) * s = u) (n : ℕ) {e : ℝ} (he : 0 < e) :
    ∃ D, GridDisp n u ((1 + θ) * a) e D := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hN0 : 0 < N := by positivity
  set c := (1 + θ) / (s * u) with hc
  have hc0 : 0 < c := by positivity
  have hS := even_schedule n
  have hle := Access.before_le 1 (n + 1 + 1)
  obtain ⟨Y, hY, h0, h1⟩ := common_control (S := even n) (n := n) hS (Nat.le_succ _)
    (fun j hj => even_grid n hj) ha (div_pos he hc0)
  have hce : c * (e / c) = e := mul_div_cancel₀ _ hc0.ne'
  -- one bound for all times
  have key : ∀ (j : ℕ) (_ : j ≤ n + 1) (G : Input 1 (n + 1 + 1) → ℝ),
      MemLp G 2 (inputs (n + 1 + 1) (even n)) →
      ∫ p, (Y p - G p) ^ 2 ∂(inputs (n + 1 + 1) (even n)) ≤
        least a * (1 - (j : ℝ) / N) + e / c →
      ∫ p, ((θ * walk (n + 1) p + (1 + θ) * Y p) / u -
        (θ * walk j p + (1 + θ) * G p) / u) ^ 2 ∂(inputs (n + 1 + 1) (even n)) ≤
          1 - (j : ℝ) / N + e := by
    intro j hj G hG hb'
    set x : Input 1 (n + 1 + 1) → ℝ :=
      fun p => ∑ i ∈ Finset.Ico j (n + 1), incr (n + 1 + 1) i p with hx
    have hxL : MemLp x 2 (inputs (n + 1 + 1) (even n)) :=
      memLp_finsetSum _ fun i _ => incr_memLp hS i
    have hxs : ∫ p, x p ^ 2 ∂(inputs (n + 1 + 1) (even n)) = 1 - (j : ℝ) / N := by
      rw [hx, incr_sq hS (by omega), Finset.sum_congr rfl fun i hi =>
        even_grid n (by have := (Finset.mem_Ico.1 hi).2; omega), Finset.sum_const, Nat.card_Ico,
        nsmul_eq_mul, Nat.cast_sub hj]
      push_cast
      rw [← hN]; field_simp
    have i1 : Integrable (fun p => θ * x p ^ 2) (inputs (n + 1 + 1) (even n)) :=
      hxL.integrable_sq.const_mul _
    have i2 : Integrable (fun p => (1 + θ) / s * (Y p - G p) ^ 2)
        (inputs (n + 1 + 1) (even n)) := (hY.sq.sub hG).integrable_sq.const_mul _
    have hp : ∀ p, ((θ * walk (n + 1) p + (1 + θ) * Y p) / u -
        (θ * walk j p + (1 + θ) * G p) / u) ^ 2 ≤
        1 / u * (θ * x p ^ 2 + (1 + θ) / s * (Y p - G p) ^ 2) := by
      intro p
      have h2 := dilate_sq (x := x p) (y := Y p - G p) hθ0 hs0 hθu
      have h3 : (θ * walk (n + 1) p + (1 + θ) * Y p) / u - (θ * walk j p + (1 + θ) * G p) / u =
          (θ * x p + (1 + θ) * (Y p - G p)) / u := by
        rw [walk_split hj p]; ring
      rw [h3, div_pow, div_le_iff₀ (by positivity)]
      refine h2.trans (le_of_eq ?_)
      field_simp
    calc _ ≤ ∫ p, 1 / u * (θ * x p ^ 2 + (1 + θ) / s * (Y p - G p) ^ 2)
          ∂(inputs (n + 1 + 1) (even n)) :=
          integral_mono_of_nonneg (Eventually.of_forall fun p => sq_nonneg _)
            ((i1.add i2).const_mul _) (Eventually.of_forall hp)
      _ = 1 / u * (θ * (1 - (j : ℝ) / N) + (1 + θ) / s *
            ∫ p, (Y p - G p) ^ 2 ∂(inputs (n + 1 + 1) (even n))) := by
          rw [integral_const_mul, integral_add i1 i2, integral_const_mul, integral_const_mul, hxs]
      _ ≤ 1 / u * (θ * (1 - (j : ℝ) / N) + (1 + θ) / s * (s ^ 2 * (1 - (j : ℝ) / N) + e / c)) := by
          have h4 : 0 ≤ 1 - (j : ℝ) / N := by
            rw [sub_nonneg, div_le_one hN0, hN]; exact_mod_cast hj
          have h5 := mul_le_mul_of_nonneg_right hbs h4
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          have h6 : 0 ≤ (1 + θ) / s := by positivity
          have := mul_le_mul_of_nonneg_left (hb'.trans (add_le_add_left h5 (e / c))) h6
          linarith
      _ = (θ + (1 + θ) * s) / u * (1 - (j : ℝ) / N) + c * (e / c) := by
          rw [mul_comm c, div_mul_cancel₀ _ hc0.ne', hc]; field_simp; ring
      _ = _ := by rw [hθu, div_self hu0.ne', one_mul, hce]
  set D : Input 1 (n + 1 + 1) → Fin 1 → ℝ :=
    fun p _ => (θ * walk (n + 1) p + (1 + θ) * Y p) / u with hD
  have hDm : ∀ j ≤ n + 1, ∀ G : Input 1 (n + 1 + 1) → ℝ, Measurable[before 1 (n + 1 + 1) j] G →
      Measurable[before 1 (n + 1 + 1) j] fun p => (θ * walk j p + (1 + θ) * G p) / u :=
    fun j _ G hG => ((walk_before.const_mul θ).add (hG.const_mul (1 + θ))).div_const u
  have hDL : ∀ j ≤ n + 1, ∀ G : Input 1 (n + 1 + 1) → ℝ, Measurable[before 1 (n + 1 + 1) j] G →
      MemLp G 2 (inputs (n + 1 + 1) (even n)) →
      MemLp (fun p => (θ * walk j p + (1 + θ) * G p) / u) 2 (inputs (n + 1 + 1) (even n)) := by
    intro j hj G hG hG2
    refine (((((walk_memLp hS j).const_mul θ).add (hG2.const_mul (1 + θ))).const_mul
      u⁻¹).congr_norm ?_ ?_)
    · exact ((hDm j hj G hG).mono (hle _) le_rfl).aestronglyMeasurable
    · exact Eventually.of_forall fun p => by rw [div_eq_inv_mul]; rfl
  have hD2 : MemLp D 2 (inputs (n + 1 + 1) (even n)) :=
    memLp_pi_iff.2 fun _ => hDL (n + 1) le_rfl Y hY.meas hY.sq
  refine ⟨D, ?_, hD2, fun p => ?_, ?_, fun j hj => ?_⟩
  · exact @measurable_pi_lambda _ _ _ (before 1 (n + 1 + 1) (n + 1)) _ _ fun _ =>
      hDm (n + 1) le_rfl Y hY.meas
  · have e1 : walk (n + 1) p + u * D p 0 = (1 + θ) * (walk (n + 1) p + Y p) := by
      simp only [hD]; field_simp; ring
    rw [e1, abs_mul, abs_of_pos (by linarith : 0 < 1 + θ)]
    exact mul_le_mul_of_nonneg_left (hY.out p) (by linarith)
  · have h2 := key 0 (Nat.zero_le _) (fun _ => 0) MemLp.zero (by simpa using h0)
    refine le_trans (le_of_eq (integral_congr_ae (Eventually.of_forall fun p => ?_)))
      (h2.trans (le_of_eq (by simp)))
    simp [walk, hD]
  · obtain ⟨G, g1, g2, g3⟩ := h1 ⟨j, by omega⟩
    have h2 := key j (by omega) G g2 (by simpa using g3)
    exact (Access.condExp_best (hle j) (hDL (n + 1) le_rfl Y hY.meas hY.sq)
      (hDL j (by omega) G g1 g2) (hDm j (by omega) G g1).stronglyMeasurable).trans h2

end Band
