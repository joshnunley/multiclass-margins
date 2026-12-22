import Pursuit.RaiseLow
/-! **The total increment.** From one dimension to the next, with the number of rows in proportion,
the interpolated log normalizer grows by at least the infimum of the formula in the limit, and by
at least a constant always. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology BoundedContinuousFunction MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered Projection.Observation Projection.Clock Projection.Clock.Bulk Projection.Pressure
open Projection.Pressure.Direct (spin)

theorem dues_nonneg {ρ L τ R b P q : ℝ} (hρ : 0 ≤ ρ) (hτ : 0 ≤ τ) (hb : 0 ≤ b) (hq : 0 ≤ q) : 0 ≤ dues ρ L τ R b P q := by
  have s0 : 0 ≤ swell ρ L R b P q := (Real.exp_pos _).le
  have := Real.pi_pos
  have l := mul_self_nonneg L
  unfold dues; positivity

/-- The value of one row is bounded. -/
theorem cell_abs {k : ℕ} {s : Fin k → ℝ} (h0 : ∀ i, 0 < s i) {κ κ' : Type} [Fintype κ] [Fintype κ'] {Y : Type} [MeasurableSpace Y] (ν : Measure Y) [IsProbabilityMeasure ν] (h : Pot Y κ) (C : κ → Coef κ' k) : |cellOf ν s h C| ≤ h.b := by
  have li := mass1_light (ι := κ') (le_refl (0:ℝ))
  have t := slab_tame h C
  have z : Tame (fun y => 0 * mass1 y) (fun _ : Y × (κ' → ℝ) => (0:ℝ)) (fun _ : (Y × (κ' → ℝ)) × (Fin k → κ' → ℝ) => (0:ℝ)) := ⟨measurable_const, fun _ _ => by simp⟩
  have c0 (p : Y × (κ' → ℝ)) : value (gauss κ') k s (fun _ : (Y × (κ' → ℝ)) × (Fin k → κ' → ℝ) => (0:ℝ)) p = 0 := value_const k s h0 (F := fun _ => 0) (fun _ _ => rfl) p
  have bd (p : Y × (κ' → ℝ)) (y : Fin k → κ' → ℝ) : |slab h C (p, y)| ≤ h.b := by
    have := t.grow p y
    simpa using this
  have one (p : Y × (κ' → ℝ)) : ‖value (gauss κ') k s (slab h C) p‖ ≤ h.b := by
    rw [Real.norm_eq_abs, abs_le]
    have a := value_rise li k s h0 t z (c := h.b) (fun q => by have := (abs_le.mp (bd q.1 q.2)).2; linarith) p
    have b := value_rise li k s h0 z t (c := h.b) (fun q => by have := (abs_le.mp (bd q.1 q.2)).1; linarith) p
    rw [c0] at a b
    constructor <;> linarith
  have := norm_integral_le_of_norm_le_const (μ := ν.prod (gauss κ')) (Eventually.of_forall one)
  rwa [probReal_univ, mul_one] at this

/-- Without a field the value at the root is zero. -/
theorem root_still {r : Type} [Fintype r] [DecidableEq r] {k : ℕ} {s : Fin k → ℝ} (h0 : ∀ i, 0 < s i) {R : ℝ} (hR : gauss r (cube r R) ≠ 0) (y : r → ℝ) : root (gauss r) s (boxed r R) (lode (fun _ : Fin (k + 1) => 0) 0 R) y = 0 := by
  have : IsProbabilityMeasure (boxed r R) := cond_isProbabilityMeasure hR
  refine value_const k s h0 (F := fun _ => 0) (fun p x => ?_) y
  have e (z : r → ℝ) : lode (fun _ : Fin (k + 1) => (0 : Mat r)) 0 R (p, x) z = 0 := by
    rw [lode, beamer_pair, bilin_dot]; simp
  rw [pool]; simp [e]

namespace Floor
section general
variable {r : Type} [Fintype r] [DecidableEq r] {Y : Type} [MeasurableSpace Y] (F : Floor r Y)

/-- The increment from its parts. -/
theorem gain_ge (n N : ℕ) (x : ℕ → ℝ) {V g ε : ℝ} (ε0 : 0 ≤ ε) (h0 : F.lev n N x (F.rows (N + 1)) + g ≤ F.lev n (N + 1) x (F.rows (N + 1)))
    (h1 : F.lev n N x (F.rows (N + 1) + 1) + g ≤ F.lev n (N + 1) x (F.rows (N + 1) + 1)) (hV : ∀ m, F.rows N ≤ m → m ≤ F.rows (N + 1) → |F.lev n N x (m + 1) - F.lev n N x m - V| ≤ ε) :
    F.α * V + g - (⌈F.α⌉₊ + 2) * ε ≤ F.gain n N x := by
  have α0 := F.α0
  have e : F.α * ((F.D₀ + (N + 1) : ℕ) : ℝ) = F.α * (F.D₀ + N : ℕ) + F.α := by push_cast; ring
  have y0 : 0 ≤ F.α * ((F.D₀ + N : ℕ) : ℝ) := mul_nonneg α0 (Nat.cast_nonneg _)
  have a := tilt_step (F := F.lev n N x) (V := V) y0 (show F.α * ((F.D₀ + N : ℕ) : ℝ) ≤ F.α * ((F.D₀ + (N + 1) : ℕ) : ℝ) by rw [e]; linarith) ε0 (J := ⌈F.α⌉₊) (F.rows_next N).2 hV
  have b := tilt_up (F₀ := F.lev n N x) (F₁ := F.lev n (N + 1) x) (g := g) (mul_nonneg α0 (Nat.cast_nonneg (F.D₀ + (N + 1)))) h0 h1
  have c : F.α * ((F.D₀ + (N + 1) : ℕ) : ℝ) - F.α * ((F.D₀ + N : ℕ) : ℝ) = F.α := by rw [e]; ring
  rw [c] at a
  have d := (abs_le.mp a).1
  rw [gain]; linarith

theorem rows_room {N m : ℕ} (h : m ≤ F.rows (N + 1)) : m + 1 ≤ F.sizes.M N := by
  have a := (F.rows_next N).2
  change m + 1 ≤ F.rows N + (⌈F.α⌉₊ + 5)
  omega

variable [∀ N, MeasurableSpace (Matrix (Fin N) r ℝ)] [∀ N, BorelSpace (Matrix (Fin N) r ℝ)]

/-- The rows near the given number. -/
theorem rows_near (n N : ℕ) (x : ℕ → ℝ) {C : Fin (F.k n + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) {m : ℕ} (h0 : F.rows N ≤ m) (h1 : m ≤ F.rows (N + 1)) :
    |F.lev n N x (m + 1) - F.lev n N x m - cellOf F.ν (F.s n) F.h fun α l β => C l α β| ≤ 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (F.scene n N x).dev (F.E N) C))) := by
  let _ : MeasurableSpace (Mat r) := borel _
  have _ : BorelSpace (Mat r) := ⟨rfl⟩
  have _ : SecondCountableTopology (Mat r) := inferInstance
  refine (F.lev_row n N (F.rows_room h1) x hC).trans ?_
  have := dev_near F n N x hC (h0.trans (Nat.le_succ m)) (F.rows_room h1)
  gcongr

theorem dev_bound (n N : ℕ) (x : ℕ → ℝ) {C : Fin (F.k n + 1) → Mat r} (hC : ∑ l, C l * (C l)ᵀ = 1) (E : Finset (Fin (F.sizes.M N))) : (F.scene n N x).dev E C ≤ Fintype.card r * (Fintype.card r * 2) :=
  (le_abs_self _).trans ((F.scene n N x).av_bound E 2 (Φ := fun _ z => (F.scene n N x).off C (z 0) (z 1)) ((F.scene n N x).off_meas C) fun _ z => (F.scene n N x).off_bound hC (z 0) (z 1))

/-- **The increments are bounded from below.** -/
theorem gain_floor (inv : ∀ N, Rotation.Invariant ((F.σ N).map fr)) (t : Sharp F.h) : ∃ κ : ℝ, ∀ᶠ N in atTop, ∀ (n : ℕ) (x : ℕ → ℝ), (∀ i, x i ∈ Ioc (1:ℝ) 2) → -κ ≤ F.gain n N x := by
  have L0 := F.h.L0
  have b0 := F.h.b0
  have α0 := F.α0
  set ρ : ℝ := (Fintype.card r : ℝ) with hρ
  have ρ0 : 0 ≤ ρ := Nat.cast_nonneg _
  set δ : ℝ := min (1 / 8) (1 / (52 * ρ + 1)) with hδ
  have δ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have δ1 : δ ≤ 1 / 8 := min_le_left _ _
  have δ2 : 52 * δ * (ρ * 1 ^ 2) ≤ 1 := by
    have : δ * (52 * ρ + 1) ≤ 1 := by rw [← le_div_iff₀ (by positivity)]; exact min_le_right _ _
    nlinarith
  set g₀ : ℝ := (gauss r).real (cube r 1) with hg
  have g0 : 0 < g₀ := cube_pos one_pos
  set q : ℝ := F.α + F.spare with hq
  have q0 : 0 ≤ q := by positivity
  set B : ℝ := dues ρ F.h.L t.toll 1 0 0 q with hB
  have B0 : 0 ≤ B := dues_nonneg ρ0 t.toll_nonneg le_rfl q0
  set T : ℝ := 1 + 1 + ρ * (ρ * 2) + ρ * (ρ * (1 ^ 2 * (1 + ρ) + 1)) + ρ * (ρ * (q * (F.h.L * F.h.L))) with hT
  set e₀ : ℝ := 4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (ρ * (ρ * 2))))) with he
  have e0 : 0 ≤ e₀ := by positivity
  refine ⟨F.α * F.h.b - (Real.log (1 / 2 * g₀) - B * T) + (⌈F.α⌉₊ + 2) * e₀, ?_⟩
  have dims : Tendsto (fun N => ((F.D₀ + N : ℕ) : ℝ)) atTop atTop := F.sizes.d_grow
  have ti := (tight_lim (r := r) δ0).comp F.sizes.grow
  filter_upwards [(F.drift_lim (ρ * 1 ^ 2)).eventually (gt_mem_nhds zero_lt_one), (dims.const_mul_atTop δ0).eventually_ge_atTop (ρ * 1 ^ 2), ti.eventually (lt_mem_nhds (show (1 / 2 : ℝ) < 1 by norm_num))] with N v1 v2 v3 n x hx
  have full := (F.P n).full
  have d1 := F.dim_one N
  have v3' : 1 / 2 < (gauss (Fin (F.D₀ + N) × r)).real {G | gram G ∈ tight (F.D₀ + N) δ} := v3
  have hT' : gauss (Fin (F.D₀ + N) × r) {G | gram G ∈ tight (F.D₀ + N) δ} ≠ 0 := fun h => by
    rw [measureReal_def, h, ENNReal.toReal_zero] at v3'; norm_num at v3'
  have hR : gauss r (cube r 1) ≠ 0 := fun h => by rw [hg, measureReal_def, h, ENNReal.toReal_zero] at g0; exact lt_irrefl _ g0
  have up (m : ℕ) (h0 : F.rows N ≤ m) (h1 : m ≤ F.sizes.M N) : F.lev n N x m + (Real.log (1 / 2 * g₀) - B * T) ≤ F.lev n (N + 1) x m := by
    have hm' : m ≤ F.sizes.M (N + 1) := h1.trans (Nat.add_le_add_right (F.rows_next _).1 _)
    have tz (d : ℕ) : trail (fun _ : Fin (F.k n + 1) => (0 : Mat r)) d = 0 := by simp [trail]
    have mq : (m / (F.D₀ + N : ℕ) : ℝ) ≤ q := by
      have a := (abs_le.mp (F.rows_rate h0 h1)).2
      have b : (F.spare : ℝ) / (F.D₀ + N : ℕ) ≤ F.spare := div_le_self (Nat.cast_nonneg _) d1
      rw [hq]; linarith
    have m0 : (0:ℝ) ≤ m / (F.D₀ + N : ℕ) := by positivity
    have key := F.lev_up inv t n N h1 hm' hx δ0 δ1 le_rfl v2 hT' hR (fun _ => 0) 0 full le_rfl (fun d _ α β => by rw [tz]; simp) le_rfl fun α β => by simp [tz]
    rw [integral_congr_ae (Eventually.of_forall fun y => root_still (F.h0 n) hR y), integral_zero, add_zero] at key
    have δ'0 : (0:ℝ) ≤ ∫ z, size1 ((m / (F.D₀ + N : ℕ) : ℝ) • hatOf F.ν (F.s n) F.h (fun α l β => (F.P n).B l α β) (passed (F.s n) z) - trail (fun _ : Fin (F.k n + 1) => (0 : Mat r)) (passed (F.s n) z)) ∂uniform := integral_nonneg fun z => size1_nonneg _
    have δ'1 : ∫ z, size1 ((m / (F.D₀ + N : ℕ) : ℝ) • hatOf F.ν (F.s n) F.h (fun α l β => (F.P n).B l α β) (passed (F.s n) z) - trail (fun _ : Fin (F.k n + 1) => (0 : Mat r)) (passed (F.s n) z)) ∂uniform ≤ ρ * (ρ * (q * (F.h.L * F.h.L))) := by
      have o (z : ℝ) : ‖size1 ((m / (F.D₀ + N : ℕ) : ℝ) • hatOf F.ν (F.s n) F.h (fun α l β => (F.P n).B l α β) (passed (F.s n) z) - trail (fun _ : Fin (F.k n + 1) => (0 : Mat r)) (passed (F.s n) z))‖ ≤ ρ * (ρ * (q * (F.h.L * F.h.L))) := by
        rw [Real.norm_of_nonneg (size1_nonneg _), tz, sub_zero]
        refine size1_le fun α β => ?_
        rw [Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg m0]
        exact mul_le_mul mq (hatOf_entry F.ν (F.h0 n) F.h _ _ α β) (abs_nonneg _) q0
      have := norm_integral_le_of_norm_le_const (μ := uniform) (Eventually.of_forall o)
      rw [probReal_univ, mul_one] at this
      exact (le_abs_self _).trans this
    have pq : size1 ((0 : Mat r) - trail (fun _ : Fin (F.k n + 1) => (0 : Mat r)) (F.k n)) ≤ 0 := by rw [tz]; simp [size1]
    have ls := (F.up n N m hx δ0 δ1 le_rfl v2 hT' hR (fun _ => 0) 0).loss_le (tree (F.h0 n) (F.h1 n) (F.hm n) _) t le_rfl δ'0 ((F.scene n N x).dev_nonneg (F.P n).B (front h1)) pq mq v1.le δ2
    have sp : ρ * (ρ * ((1 ^ 2 * (1 + ρ) + 1) / (F.D₀ + N : ℕ))) ≤ ρ * (ρ * (1 ^ 2 * (1 + ρ) + 1)) := by
      have : (1 ^ 2 * (1 + ρ) + 1) / ((F.D₀ + N : ℕ) : ℝ) ≤ 1 ^ 2 * (1 + ρ) + 1 := div_le_self (by positivity) d1
      gcongr
    have ls' : _ ≤ B * T := ls.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add (add_le_add v1.le δ2) (F.dev_bound n N x full (front h1))) sp) δ'1) B0)
    have k2 := (sub_le_sub_left ls' _).trans key
    have lo : Real.log (1 / 2 * g₀) ≤ Real.log ((gauss (Fin (F.D₀ + N) × r)).real {G | gram G ∈ tight (F.D₀ + N) δ} * (gauss r).real (cube r 1)) :=
      Real.log_le_log (by positivity) (mul_le_mul_of_nonneg_right v3'.le g0.le)
    linarith
  have rw1 (m : ℕ) (h0 : F.rows N ≤ m) (h1 : m ≤ F.rows (N + 1)) : |F.lev n N x (m + 1) - F.lev n N x m - cellOf F.ν (F.s n) F.h fun α l β => (F.P n).B l α β| ≤ e₀ := by
    refine (F.rows_near n N x full h0 h1).trans ?_
    have := F.dev_bound n N x full (F.E N)
    rw [he]; gcongr
  have fin := F.gain_ge n N x e0 (up _ (F.rows_next N).1 ((Nat.le_succ _).trans (F.rows_room le_rfl))) (up _ ((F.rows_next N).1.trans (Nat.le_succ _)) (F.rows_room le_rfl)) rw1
  have c := (abs_le.mp (cell_abs (F.h0 n) F.ν F.h fun α l β => (F.P n).B l α β)).1
  have c' := mul_le_mul_of_nonneg_left c α0
  linarith
end general

section limit
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {F : Floor (Fin r) Y}
variable [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)] [MeasurableSpace (Mat (Fin r))] [BorelSpace (Mat (Fin r))] [SecondCountableTopology (Mat (Fin r))]

/-- **The increments in the limit.** -/
theorem gain_low [Nonempty (Fin r)] {pick : ℕ → ℕ} (hp : Tendsto pick atTop atTop) {x : ℕ → ℝ} (hx : ∀ i, x i ∈ Ioc (1:ℝ) 2)
    (H : ∀ (l : List (Name (Fin r))) (n : ℕ) (i : Fin n) (f : (Fin n × Fin n → Block (Fin r)) →ᵇ ℝ), Tendsto (fun j => defect ((F.march hp hx).law j : Measure (Sheet (Block (Fin r)))) (Bulk.mono l) i f) atTop (𝓝 0))
    (t : Sharp F.h) (inv : ∀ N, Rotation.Invariant ((F.σ N).map fr)) {I : ℝ} (hI : ∀ p : Law.Path r, I ≤ F.h.price F.ν F.α p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, I - ε ≤ F.gain n (pick n) x := by
  by_contra bad
  rw [Filter.not_eventually] at bad
  obtain ⟨φ, h1, h2⟩ := extraction_of_frequently_atTop bad
  obtain ⟨ψ, hψ, μ, q, p, C, Z'⟩ := ((F.march hp hx).sub h1).settle fun l n i f => (H l n i f).comp h1.tendsto_atTop
  have hχ : StrictMono (φ ∘ ψ) := h1.comp hψ
  have Z : Settled ((F.march hp hx).sub hχ) μ q p C := Z'
  set χ := φ ∘ ψ with hχ'
  have ε4 : 0 < ε / 4 := by linarith
  have a1 := raise_low Z t inv ε4 (m := fun n => F.rows (pick (χ n) + 1)) (fun n => (F.rows_next _).1) (fun n => (Nat.le_succ _).trans (F.rows_room le_rfl))
  have a2 := raise_low Z t inv ε4 (m := fun n => F.rows (pick (χ n) + 1) + 1) (fun n => (F.rows_next _).1.trans (Nat.le_succ _)) (fun n => F.rows_room le_rfl)
  obtain ⟨L, y⟩ := Z.pair t (fun n => inv (pick (χ n))) F.α0
  rw [mix_eq] at y
  have cv (n) : ∀ d ≤ F.k (χ n), trail (C n) d = onto (F.s (χ n)) q d := fun d hd => by
    have := Z.cov n d hd
    rw [mid_eq] at this
    exact this
  have a3 := price_low y Z.track.mono Z.track.pos Z.track.cap (fun n => F.h0 (χ n)) (fun n => F.h1 (χ n)) (fun n => F.hm (χ n)) ((F.march hp hx).sub hχ).near (fun z hz => ((F.march hp hx).sub hχ).not_top hz) cv F.ν F.h F.α0 hI ε4
  have dv : Tendsto (fun n => (F.scene (χ n) (pick (χ n)) x).dev (F.E (pick (χ n))) (C n)) atTop (𝓝 0) := Z.dev
  have a4 : Tendsto (fun n => (⌈F.α⌉₊ + 2) * (4 * (F.h.L ^ 2 * (Real.exp (8 * F.h.b) * (Real.exp (4 * F.h.b * F.spare) * (F.scene (χ n) (pick (χ n)) x).dev (F.E (pick (χ n))) (C n)))))) atTop (𝓝 0) := by
    have := ((((dv.const_mul (Real.exp (4 * F.h.b * F.spare))).const_mul (Real.exp (8 * F.h.b))).const_mul (F.h.L ^ 2)).const_mul 4).const_mul ((⌈F.α⌉₊ : ℝ) + 2)
    simpa only [mul_zero] using this
  obtain ⟨n, b1, b2, b3, b4⟩ := (a1.and (a2.and (a3.and (a4.eventually (gt_mem_nhds ε4))))).exists
  have D0 := (F.scene (χ n) (pick (χ n)) x).dev_nonneg (C n) (F.E (pick (χ n)))
  have g := F.gain_ge (χ n) (pick (χ n)) x (by positivity) b1 b2 fun m m0 m1 => F.rows_near (χ n) (pick (χ n)) x (Z.full n) m0 m1
  refine h2 (ψ n) ?_
  change I - ε ≤ F.gain (χ n) (pick (χ n)) x
  linarith
end limit
end Floor
end Projection.Gibbs
#print axioms Projection.Gibbs.cell_abs
#print axioms Projection.Gibbs.Floor.gain_floor
#print axioms Projection.Gibbs.Floor.gain_low
