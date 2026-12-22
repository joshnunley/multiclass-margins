import Pursuit.LowerBound
import Pursuit.FrameExist
import Pursuit.Cool
/-! **The limit of the means for smooth potentials.** The mean log normalizer depends on the rows
only through their number, and changes by a bounded amount with each row. So the two bounds hold for
any numbers of rows in proportion to the dimension. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix
open scoped ENNReal Topology MatrixOrder Matrix.Norms.L2Operator
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
open Projection.Cascade Projection.Ordered

/-- Log normalizers of close energies are close. -/
theorem log_close {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f g : Ω → ℝ} (mf : Measurable f) (mg : Measurable g) {C C' : ℝ} (hf : ∀ u, |f u| ≤ C) (hg : ∀ u, |g u| ≤ C')
    {c : ℝ} (h : ∀ u, |f u - g u| ≤ c) : |Real.log (∫ u, Real.exp (f u) ∂μ) - Real.log (∫ u, Real.exp (g u) ∂μ)| ≤ c := by
  have int {f : Ω → ℝ} {C : ℝ} (mf : Measurable f) (hf : ∀ u, |f u| ≤ C) : Integrable (fun u => Real.exp (f u)) μ :=
    Integrable.of_bound mf.exp.aestronglyMeasurable (Real.exp C) (Eventually.of_forall fun u => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]; exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hf u)))
  have one {f g : Ω → ℝ} {C C' : ℝ} (mf : Measurable f) (mg : Measurable g) (hf : ∀ u, |f u| ≤ C) (hg : ∀ u, |g u| ≤ C') (h : ∀ u, f u ≤ g u + c) :
      Real.log (∫ u, Real.exp (f u) ∂μ) ≤ Real.log (∫ u, Real.exp (g u) ∂μ) + c := by
    have m := integral_mono (int mf hf) ((int mg hg).mul_const (Real.exp c)) fun u => by
      change Real.exp (f u) ≤ Real.exp (g u) * Real.exp c
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (h u)
    rw [integral_mul_const] at m
    have a := Real.log_le_log (integral_exp_pos (int mf hf)) m
    rwa [Real.log_mul (integral_exp_pos (int mg hg)).ne' (Real.exp_pos _).ne', Real.log_exp] at a
  have a := one mf mg hf hg fun u => by linarith [(abs_le.mp (h u)).2]
  have b := one mg mf hg hf fun u => by linarith [(abs_le.mp (h u)).1]
  rw [abs_le]; constructor <;> linarith

theorem mean_bound {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {f : Ω → ℝ} {c : ℝ} (h : ∀ x, |f x| ≤ c) : |∫ x, f x ∂μ| ≤ c := by
  have a := norm_integral_le_of_norm_le_const (μ := μ) (f := f) (C := c) (Eventually.of_forall h)
  rwa [probReal_univ, mul_one] at a

section rows
variable {r : Type} [Fintype r] [DecidableEq r] {M N : ℕ} {Y : Type} [MeasurableSpace Y]

/-- The energy of the rows for any potential. -/
def rowheat (F : Y → (r → ℝ) → ℝ) (E : Finset (Fin M)) (y : Fin M → Y) (g : Fin M × Fin N → ℝ) (u : St N r) : ℝ := ∑ i ∈ E, F (y i) fun α => ∑ a, fr u a α * g (i, a)

/-- The mean log normalizer for any potential. -/
def meanlog (F : Y → (r → ℝ) → ℝ) (ν : Measure Y) (ρ : Measure (St N r)) (E : Finset (Fin M)) : ℝ :=
  ∫ z, Real.log (∫ u, Real.exp (rowheat F E z.1 z.2 u) ∂ρ) ∂(Measure.pi fun _ : Fin M => ν).prod (gauss (Fin M × Fin N))

theorem quench_eq (h : Pot Y r) (ν : Measure Y) (ρ : Measure (St N r)) (E : Finset (Fin M)) : quench h ν ρ E = meanlog h.f ν ρ E := rfl

variable {F F' : Y → (r → ℝ) → ℝ} {B B' : ℝ} {ν : Measure Y} [IsProbabilityMeasure ν] {ρ : Measure (St N r)} [IsProbabilityMeasure ρ]

theorem rowheat_meas (mF : Measurable (Function.uncurry F)) (E : Finset (Fin M)) :
    Measurable (Function.uncurry fun (z : (Fin M → Y) × (Fin M × Fin N → ℝ)) (u : St N r) => rowheat F E z.1 z.2 u) := by
  refine Finset.measurable_fun_sum _ fun i _ => ?_
  have ma : Measurable fun q : ((Fin M → Y) × (Fin M × Fin N → ℝ)) × St N r => (q.1.1 i, fun α => ∑ a, fr q.2 a α * q.1.2 (i, a)) :=
    ((measurable_pi_apply i).comp measurable_fst.fst).prodMk (measurable_pi_lambda _ fun α => Finset.measurable_fun_sum _ fun a _ =>
      ((fr_meas a α).comp measurable_snd).mul ((measurable_pi_apply (i, a)).comp measurable_fst.snd))
  exact mF.comp ma

theorem rowheat_sec (mF : Measurable (Function.uncurry F)) (E : Finset (Fin M)) (z : (Fin M → Y) × (Fin M × Fin N → ℝ)) : Measurable (rowheat F E z.1 z.2 : St N r → ℝ) :=
  (rowheat_meas mF E).comp (measurable_const.prodMk measurable_id)

theorem rowheat_le (hB : ∀ y x, |F y x| ≤ B) (E : Finset (Fin M)) (y : Fin M → Y) (g : Fin M × Fin N → ℝ) (u : St N r) : |rowheat F E y g u| ≤ E.card * B := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hB _ _).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul]

theorem meanlog_int (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (E : Finset (Fin M)) :
    Integrable (fun z : (Fin M → Y) × (Fin M × Fin N → ℝ) => Real.log (∫ u, Real.exp (rowheat F E z.1 z.2 u) ∂ρ)) ((Measure.pi fun _ : Fin M => ν).prod (gauss (Fin M × Fin N))) := by
  refine Integrable.of_bound ((rowheat_meas mF E).exp.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable.log.aestronglyMeasurable (E.card * B) (Eventually.of_forall fun z => ?_)
  have a := log_close (μ := ρ) (rowheat_sec mF E z) (measurable_const (a := (0:ℝ))) (rowheat_le hB E z.1 z.2) (C' := 0) (fun _ => by simp) (c := E.card * B) fun u => by
    rw [sub_zero]; exact rowheat_le hB E z.1 z.2 u
  simpa using a

/-- Close energies have close means. -/
theorem meanlog_near (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (mF' : Measurable (Function.uncurry F')) (hB' : ∀ y x, |F' y x| ≤ B') {E E' : Finset (Fin M)} {c : ℝ}
    (h : ∀ (y : Fin M → Y) (g : Fin M × Fin N → ℝ) (u : St N r), |rowheat F E y g u - rowheat F' E' y g u| ≤ c) : |meanlog F ν ρ E - meanlog F' ν ρ E'| ≤ c := by
  rw [meanlog, meanlog, ← integral_sub (meanlog_int mF hB E) (meanlog_int mF' hB' E')]
  refine mean_bound fun z => ?_
  exact log_close (rowheat_sec mF E z) (rowheat_sec mF' E' z) (rowheat_le hB E z.1 z.2) (rowheat_le hB' E' z.1 z.2) (h z.1 z.2)

/-- Only the number of rows counts. -/
theorem meanlog_front (mF : Measurable (Function.uncurry F)) {m : ℕ} (hm : m ≤ M) : meanlog F ν ρ (front hm) = meanlog F ν ρ (Finset.univ : Finset (Fin m)) := by
  have i1 : Function.Injective (Fin.castLE hm) := Fin.castLE_injective hm
  have i2 : Function.Injective fun q : Fin m × Fin N => (Fin.castLE hm q.1, q.2) := fun p q h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (i1 h.1) h.2
  have q := (draw_sub (μ := ν) i1).prod (draw_sub (μ := gaussianReal 0 1) i2)
  have mL : AEStronglyMeasurable (fun z : (Fin m → Y) × (Fin m × Fin N → ℝ) => Real.log (∫ u, Real.exp (rowheat F Finset.univ z.1 z.2 u) ∂ρ)) ((Measure.pi fun _ : Fin m => ν).prod (gauss (Fin m × Fin N))) :=
    ((rowheat_meas mF Finset.univ).exp.stronglyMeasurable.integral_prod_right (ν := ρ)).measurable.log.aestronglyMeasurable
  have j := integral_map (μ := (Measure.pi fun _ : Fin M => ν).prod (gauss (Fin M × Fin N))) q.measurable.aemeasurable (by rw [q.map_eq]; exact mL)
  rw [q.map_eq] at j
  rw [meanlog, meanlog, j]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  have e (u : St N r) : rowheat F (front hm) z.1 z.2 u = rowheat F Finset.univ (fun i => z.1 (Fin.castLE hm i)) (fun q : Fin m × Fin N => z.2 (Fin.castLE hm q.1, q.2)) u := by
    rw [rowheat, front, Finset.sum_map]; rfl
  change Real.log (∫ u, Real.exp (rowheat F (front hm) z.1 z.2 u) ∂ρ) = _
  simp only [e]
  rfl

/-- Each row changes the mean by a bounded amount. -/
theorem meanlog_rows (mF : Measurable (Function.uncurry F)) (hB : ∀ y x, |F y x| ≤ B) (m m' : ℕ) :
    |meanlog F ν ρ (Finset.univ : Finset (Fin m)) - meanlog F ν ρ (Finset.univ : Finset (Fin m'))| ≤ |(m:ℝ) - m'| * B := by
  have one {m m' : ℕ} (h : m ≤ m') : |meanlog F ν ρ (Finset.univ : Finset (Fin m)) - meanlog F ν ρ (Finset.univ : Finset (Fin m'))| ≤ ((m':ℝ) - m) * B := by
    rw [← meanlog_front mF h]
    refine meanlog_near mF hB mF hB fun y g u => ?_
    have e : rowheat F Finset.univ y g u - rowheat F (front h) y g u = ∑ i ∈ Finset.univ \ front h, F (y i) fun α => ∑ a, fr u a α * g (i, a) := by
      rw [rowheat, rowheat, ← Finset.sum_sdiff (Finset.subset_univ (front h)), add_sub_cancel_right]
    rw [abs_sub_comm, e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hB _ _).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset (Finset.subset_univ _), front_card, Finset.card_univ, Fintype.card_fin, Nat.cast_sub h]
  rcases le_total m m' with h | h
  · refine (one h).trans (le_of_eq ?_)
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
  · rw [abs_sub_comm]
    refine (one h).trans (le_of_eq ?_)
    rw [abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr h))]
end rows

section limit
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]

/-- The formula is bounded below. -/
theorem price_ge {F : Y → (Fin r → ℝ) → ℝ} {L B : ℝ} (hF : ∀ y, Law.Tame L B (fun v : Law.Ev r => F y v.ofLp)) {α : ℝ} (α0 : 0 ≤ α) (p : Law.Path r) :
    -(α * B) ≤ p.A + α * ∫ y, Law.chain p.steps (fun v : Law.Ev r => F y v.ofLp) 0 ∂ν := by
  have a : |∫ y, Law.chain p.steps (fun v : Law.Ev r => F y v.ofLp) 0 ∂ν| ≤ B := mean_bound fun y => (Law.chain_tame (hF y) p.steps_good).bdd 0
  have b := mul_le_mul_of_nonneg_left (abs_le.mp a).1 α0
  linarith [p.A_nonneg]

variable [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]

/-- The lower bound for all large dimensions and all invariant laws. -/
theorem quench_all [Nonempty (Fin r)] (h : Pot Y (Fin r)) (t : Sharp h) {α : ℝ} (α0 : 0 ≤ α) {I : ℝ} (hI : ∀ p : Law.Path r, I ≤ h.price ν α p) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ d : ℕ in atTop, ∀ ρ : Measure (St d (Fin r)), IsProbabilityMeasure ρ → Rotation.Invariant (ρ.map fr) → I - ε ≤ quench h ν ρ (Finset.univ : Finset (Fin ⌊α * (d:ℝ)⌋₊)) / d := by
  have r0 : 0 < r := Fin.pos_iff_nonempty.mpr inferInstance
  choose τ pτ iτ using fun N : ℕ => Rotation.exists_invariant (r := r) (d := r + N) (Nat.le_add_right r N)
  choose σ pσ eσ using fun N : ℕ => exists_state (iτ N)
  have inv (N : ℕ) : Rotation.Invariant ((σ N).map fr) := by rw [eσ N]; exact iτ N
  obtain ⟨s, hs⟩ := pressure_lower h t ν r0 σ inv α0 hI hε
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop (r + N₀)] with d hd ρ pρ iρ
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right r N₀).trans hd)
  have a := hN N (by omega)
  rw [quench_eq, meanlog_front h.f_meas] at a
  rw [state_unique iρ (inv N)]
  exact a

/-- **The limit of the means for a smooth potential.** -/
theorem sharp_limit [Nonempty (Fin r)] (h : Pot Y (Fin r)) (t : Sharp h) {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) {α : ℝ} (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α))
    (ρ : ∀ k, Measure (St (d k) (Fin r))) [∀ k, IsProbabilityMeasure (ρ k)] (inv : ∀ k, Rotation.Invariant ((ρ k).map fr)) :
    Tendsto (fun k => quench h ν (ρ k) (Finset.univ : Finset (Fin (n k))) / d k) atTop (𝓝 (⨅ p : Law.Path r, h.price ν α p)) := by
  have α0 : 0 ≤ α := ge_of_tendsto' hn fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have bd : BddBelow (range fun p : Law.Path r => h.price ν α p) := ⟨-(α * h.b), by rintro _ ⟨p, rfl⟩; exact price_ge (fun y => h.tame y) α0 p⟩
  have d0 : ∀ᶠ k in atTop, 0 < d k := hd.eventually_gt_atTop 0
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · set I := ⨅ p : Law.Path r, h.price ν α p with hId
    set ε := (I - a) / 3 with hε
    have ε0 : 0 < ε := by rw [hε]; linarith
    have low := hd.eventually (quench_all (ν := ν) h t α0 (I := I) (fun p => ciInf_le bd p) ε0)
    have dR : Tendsto (fun k => (d k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hd
    have fl : Tendsto (fun k => (⌊α * (d k : ℝ)⌋₊ : ℝ) / d k) atTop (𝓝 α) := (tendsto_nat_floor_mul_div_atTop α0).comp dR
    have gap : Tendsto (fun k => |(n k : ℝ) / d k - (⌊α * (d k : ℝ)⌋₊ : ℝ) / d k| * h.b) atTop (𝓝 0) := by
      have := ((hn.sub fl).abs).mul_const h.b
      simpa using this
    filter_upwards [low, d0, gap.eventually (gt_mem_nhds ε0)] with k h1 h2 h3
    have dk : (0:ℝ) < d k := Nat.cast_pos.mpr h2
    have a1 := h1 (ρ k) inferInstance (inv k)
    have a2 := meanlog_rows (ν := ν) (ρ := ρ k) h.f_meas h.f_le (n k) ⌊α * (d k : ℝ)⌋₊
    have a3 : |quench h ν (ρ k) (Finset.univ : Finset (Fin (n k))) / d k - quench h ν (ρ k) (Finset.univ : Finset (Fin ⌊α * (d k:ℝ)⌋₊)) / d k| ≤ |(n k : ℝ) / d k - (⌊α * (d k : ℝ)⌋₊ : ℝ) / d k| * h.b := by
      rw [← sub_div, ← sub_div, abs_div, abs_div, abs_of_pos dk, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right a2 dk.le
    have a4 := (abs_le.mp a3).1
    have e3 : ε * 3 = I - a := by rw [hε]; ring
    linarith
  · obtain ⟨p, hp⟩ := exists_lt_of_ciInf_lt ha
    set ε := (a - h.price ν α p) / 2 with hε
    have ε0 : 0 < ε := by rw [hε]; linarith
    obtain ⟨k₀, hk⟩ := eventually_atTop.mp (d0.and (hn.eventually (gt_mem_nhds (show α < α + 1 by linarith))))
    have shift : Tendsto (fun k => k + k₀) atTop atTop := tendsto_add_atTop_nat k₀
    let z : Sizes :=
    { d := fun k => d (k + k₀)
      M := fun k => n (k + k₀) + 1
      d_pos := fun k => (hk _ (Nat.le_add_left _ _)).1
      M_pos := fun k => Nat.succ_pos _
      K := α + 2
      M_le := fun k => by
        obtain ⟨h1, h2⟩ := hk (k + k₀) (Nat.le_add_left _ _)
        have h1' : (1:ℝ) ≤ d (k + k₀) := by exact_mod_cast h1
        rw [div_lt_iff₀ (by linarith)] at h2
        push_cast; linarith
      grow := hd.comp shift }
    have rate : Tendsto (fun k => ((front (Nat.le_succ (n (k + k₀)))).card : ℝ) / z.d k) atTop (𝓝 α) := by
      simp only [front_card]
      exact hn.comp shift
    have up := pressure_upper z (fun k => front (Nat.le_succ (n (k + k₀)))) rate h t ν (fun k => ρ (k + k₀)) (fun k => inv _) p ε0
    obtain ⟨N₀, hN⟩ := eventually_atTop.mp up
    filter_upwards [eventually_ge_atTop (N₀ + k₀)] with k hk'
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' ((Nat.le_add_left k₀ N₀).trans hk')
    have b := hN j (by omega)
    rw [quench_eq, meanlog_front h.f_meas] at b
    have b' : quench h ν (ρ (j + k₀)) (Finset.univ : Finset (Fin (n (j + k₀)))) / d (j + k₀) ≤ h.price ν α p + ε := b
    have e2 : ε * 2 = a - h.price ν α p := by rw [hε]; ring
    linarith
end limit
end Projection.Gibbs
#print axioms Projection.Gibbs.sharp_limit
