import Pursuit.RowLimit
import Pursuit.SmoothPot
/-! **The limit of the means for Lipschitz potentials.** A Lipschitz potential is uniformly close to
smooth ones. The mean log normalizers and the formula change by the same small amount. -/
open MeasureTheory ProbabilityTheory Set Filter Matrix WithLp
open scoped ENNReal Topology
set_option linter.unusedSectionVars false
noncomputable section
namespace Projection.Gibbs
variable {r : ℕ} {Y : Type} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν] {F F' : Y → (Fin r → ℝ) → ℝ} {L L' B B' : ℝ}

/-- A potential as a function on the Euclidean space of scores. -/
def onScores (F : Y → (Fin r → ℝ) → ℝ) (y : Y) (v : Law.Ev r) : ℝ := F y v.ofLp

theorem onScores_meas (mF : Measurable (Function.uncurry F)) : Measurable (Function.uncurry (onScores F)) :=
  mF.comp (measurable_fst.prodMk ((WithLp.measurable_ofLp 2 (Fin r → ℝ)).comp measurable_snd))

/-- The recursion is measurable in the mark and the starting point. -/
theorem chain_meas {f : Y → Law.Ev r → ℝ} (mf : Measurable (Function.uncurry f)) : ∀ {l : Law.Steps r} (_ : Law.Good l), Measurable (Function.uncurry fun y => Law.chain l (f y))
  | [], _ => mf
  | s :: l, hl => by
    have := (hl s List.mem_cons_self).2
    have ih := chain_meas mf (l := l) fun t ht => hl t (List.mem_cons_of_mem _ ht)
    have m : Measurable fun q : (Y × Law.Ev r) × Law.Ev r => Law.chain l (f q.1.1) (q.1.2 + q.2) := ih.comp (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
    by_cases h : s.1 = 0
    · have e : (Function.uncurry fun y => Law.chain (s :: l) (f y)) = fun q : Y × Law.Ev r => ∫ g, Law.chain l (f q.1) (q.2 + g) ∂s.2 := by
        funext q; simp only [Function.uncurry, Law.chain, Law.lm, if_pos h]
      rw [e]
      exact (m.stronglyMeasurable.integral_prod_right (ν := s.2)).measurable
    · have e : (Function.uncurry fun y => Law.chain (s :: l) (f y)) = fun q : Y × Law.Ev r => s.1⁻¹ * Real.log (∫ g, Real.exp (s.1 * Law.chain l (f q.1) (q.2 + g)) ∂s.2) := by
        funext q; simp only [Function.uncurry, Law.chain, Law.lm, if_neg h]
      rw [e]
      exact (((m.const_mul s.1).exp.stronglyMeasurable.integral_prod_right (ν := s.2)).measurable.log).const_mul _

/-- The row term of a path, averaged over the marks. -/
def rowterm (F : Y → (Fin r → ℝ) → ℝ) (ν : Measure Y) (p : Law.Path r) : ℝ := ∫ y, Law.chain p.steps (onScores F y) 0 ∂ν

/-- **The right side of the pressure formula.** -/
def infimum (F : Y → (Fin r → ℝ) → ℝ) (ν : Measure Y) (α : ℝ) : ℝ := ⨅ p : Law.Path r, p.A + α * rowterm F ν p

theorem rowterm_int (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) (p : Law.Path r) : Integrable (fun y => Law.chain p.steps (onScores F y) 0) ν :=
  Integrable.of_bound ((chain_meas (onScores_meas mF) p.steps_good).comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable B
    (Eventually.of_forall fun y => (Law.chain_tame (hF y) p.steps_good).bdd 0)

/-- Close potentials have close row terms. -/
theorem rowterm_near (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) (mF' : Measurable (Function.uncurry F')) (hF' : ∀ y, Law.Tame L' B' (onScores F' y))
    {ε : ℝ} (h : ∀ y x, |F y x - F' y x| ≤ ε) (p : Law.Path r) : |rowterm F ν p - rowterm F' ν p| ≤ ε := by
  rw [rowterm, rowterm, ← integral_sub (rowterm_int mF hF p) (rowterm_int mF' hF' p)]
  refine mean_bound fun y => ?_
  have a := Law.chain_le (hF y) (hF' y) p.steps_good (x := 0) (y := 0) (c := ε) fun u => by
    have := (abs_le.mp (h y (0 + u).ofLp)).2
    change F y (0 + u).ofLp ≤ F' y (0 + u).ofLp + ε
    linarith
  have b := Law.chain_le (hF' y) (hF y) p.steps_good (x := 0) (y := 0) (c := ε) fun u => by
    have := (abs_le.mp (h y (0 + u).ofLp)).1
    change F' y (0 + u).ofLp ≤ F y (0 + u).ofLp + ε
    linarith
  rw [abs_le]; constructor <;> linarith

theorem infimum_bdd (hF : ∀ y, Law.Tame L B (onScores F y)) {α : ℝ} (α0 : 0 ≤ α) : BddBelow (range fun p : Law.Path r => p.A + α * rowterm F ν p) :=
  ⟨-(α * B), by rintro _ ⟨p, rfl⟩; exact price_ge hF α0 p⟩

/-- Close potentials have close formulas. -/
theorem infimum_near (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) (mF' : Measurable (Function.uncurry F')) (hF' : ∀ y, Law.Tame L' B' (onScores F' y))
    {ε : ℝ} (h : ∀ y x, |F y x - F' y x| ≤ ε) {α : ℝ} (α0 : 0 ≤ α) : |infimum F ν α - infimum F' ν α| ≤ α * ε := by
  have a (p : Law.Path r) := mul_le_mul_of_nonneg_left (abs_le.mp (rowterm_near (ν := ν) mF hF mF' hF' h p)).2 α0
  have b (p : Law.Path r) := mul_le_mul_of_nonneg_left (abs_le.mp (rowterm_near (ν := ν) mF hF mF' hF' h p)).1 α0
  have c : infimum F ν α - α * ε ≤ infimum F' ν α := le_ciInf fun p => by
    have := ciInf_le (infimum_bdd (ν := ν) hF α0) p
    have q := a p
    rw [mul_sub] at q
    unfold infimum; linarith
  have d : infimum F' ν α - α * ε ≤ infimum F ν α := le_ciInf fun p => by
    have := ciInf_le (infimum_bdd (ν := ν) hF' α0) p
    have q := b p
    rw [mul_sub] at q
    unfold infimum; linarith
  rw [abs_le]; constructor <;> linarith

/-- A Lipschitz potential is uniformly continuous for the maximum distance, uniformly over the marks. -/
theorem tame_even (hF : ∀ y, Law.Tame L B (onScores F y)) : ∀ δ > 0, ∃ η > 0, ∀ y x x', dist x x' < η → dist (F y x) (F y x') < δ := by
  intro δ hδ
  have c0 : 0 < δ / (|L| + 1) := by positivity
  obtain ⟨η, hη, h⟩ := Metric.uniformContinuous_iff.mp (PiLp.uniformContinuous_toLp 2 (fun _ : Fin r => ℝ)) _ c0
  refine ⟨η, hη, fun y x x' hx => ?_⟩
  have one (x x' : Fin r → ℝ) (hx : dist x x' < η) : F y x < F y x' + δ := by
    have a := (hF y).lip (toLp 2 x) (toLp 2 x')
    have b : ‖(toLp 2 x : Law.Ev r) - toLp 2 x'‖ < δ / (|L| + 1) := by rw [← dist_eq_norm]; exact h hx
    have c : L * ‖(toLp 2 x : Law.Ev r) - toLp 2 x'‖ < δ := by
      refine (mul_le_mul_of_nonneg_right (le_abs_self L) (norm_nonneg _)).trans_lt ?_
      refine (mul_le_mul_of_nonneg_left b.le (abs_nonneg L)).trans_lt ?_
      rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
      nlinarith [abs_nonneg L]
    have a' : F y x ≤ F y x' + L * ‖(toLp 2 x : Law.Ev r) - toLp 2 x'‖ := a
    linarith
  rw [Real.dist_eq, abs_lt]
  have a := one x x' hx
  have b := one x' x (by rwa [dist_comm])
  constructor <;> linarith

variable [∀ N, MeasurableSpace (Matrix (Fin N) (Fin r) ℝ)] [∀ N, BorelSpace (Matrix (Fin N) (Fin r) ℝ)]

/-- **The limit of the means for a bounded Lipschitz potential.** -/
theorem lip_limit [Nonempty (Fin r)] (mF : Measurable (Function.uncurry F)) (hF : ∀ y, Law.Tame L B (onScores F y)) {n d : ℕ → ℕ} (hd : Tendsto d atTop atTop) {α : ℝ} (hn : Tendsto (fun k => (n k : ℝ) / d k) atTop (𝓝 α))
    (ρ : ∀ k, Measure (St (d k) (Fin r))) [∀ k, IsProbabilityMeasure (ρ k)] (inv : ∀ k, Rotation.Invariant ((ρ k).map fr)) :
    Tendsto (fun k => meanlog F ν (ρ k) (Finset.univ : Finset (Fin (n k))) / d k) atTop (𝓝 (infimum F ν α)) := by
  have α0 : 0 ≤ α := ge_of_tendsto' hn fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hB (y : Y) (x : Fin r → ℝ) : |F y x| ≤ B := (hF y).bdd (toLp 2 x)
  obtain ⟨y₀⟩ : Nonempty Y := ν.nonempty_of_neZero
  have B0 : 0 ≤ B := (abs_nonneg _).trans (hB y₀ 0)
  rw [Metric.tendsto_atTop']
  intro ε hε
  set η := ε / (4 * (α + 1)) with hη
  have η0 : 0 < η := by positivity
  have eη : η * (4 * (α + 1)) = ε := div_mul_cancel₀ _ (by positivity)
  obtain ⟨h, ⟨t⟩, near⟩ := exists_smooth mF hB B0 (tame_even hF) η0
  have near' (y : Y) (x : Fin r → ℝ) : |F y x - h.f y x| ≤ η := by rw [abs_sub_comm]; exact near y x
  have i1 := infimum_near (ν := ν) mF hF h.f_meas (fun y => h.tame y) near' α0
  have lim := Metric.tendsto_nhds.mp (sharp_limit (ν := ν) h t hd hn ρ inv) (ε / 4) (by positivity)
  obtain ⟨N₀, hN⟩ := eventually_atTop.mp (lim.and ((hd.eventually_gt_atTop 0).and (hn.eventually (gt_mem_nhds (show α < α + 1 by linarith)))))
  refine ⟨N₀, fun k hk => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hN k hk.le
  have dk : (0:ℝ) < d k := Nat.cast_pos.mpr h2
  have m := meanlog_near (ν := ν) (ρ := ρ k) mF hB h.f_meas h.f_le (E := (Finset.univ : Finset (Fin (n k)))) (E' := Finset.univ) (c := n k * η) fun y g u => by
    rw [rowheat, rowheat, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => near' _ _).trans (le_of_eq ?_))
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
  have m' : |meanlog F ν (ρ k) (Finset.univ : Finset (Fin (n k))) / d k - quench h ν (ρ k) (Finset.univ : Finset (Fin (n k))) / d k| ≤ (α + 1) * η := by
    rw [← sub_div, abs_div, abs_of_pos dk]
    refine (div_le_div_of_nonneg_right m dk.le).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right h3.le η0.le
  have h1' : |quench h ν (ρ k) (Finset.univ : Finset (Fin (n k))) / d k - infimum h.f ν α| < ε / 4 := h1
  rw [Real.dist_eq]
  have a1 := abs_le.mp m'
  have a2 := abs_lt.mp h1'
  have a3 := abs_le.mp i1
  have a4 : α * η ≤ (α + 1) * η := mul_le_mul_of_nonneg_right (by linarith) η0.le
  have a5 : (α + 1) * η * 4 = ε := by linarith
  rw [abs_lt]; constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
end Projection.Gibbs
#print axioms Projection.Gibbs.lip_limit
