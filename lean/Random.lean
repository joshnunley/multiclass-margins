import Extract
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Independence.InfinitePi
/-! Independent uniform labels. The frequencies converge almost surely, so the empirical laws of the
marks converge in quadratic transport distance. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ}

/-- The uniform law on the labels. -/
def die (r : ℕ) : Measure (Fin (r + 1)) := ((r:ℝ≥0∞) + 1)⁻¹ • Measure.count

theorem die_single (a : Fin (r + 1)) : die r {a} = ((r:ℝ≥0∞) + 1)⁻¹ := by simp [die]

instance : IsProbabilityMeasure (die r) := ⟨by
  rw [die, Measure.smul_apply, Measure.count_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin, smul_eq_mul]
  push_cast
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

/-- An infinite sequence of independent labels. -/
abbrev Stream (r : ℕ) := ℕ → Fin (r + 1)

/-- Its law. -/
def stream (r : ℕ) : Measure (Stream r) := Measure.infinitePi fun _ => die r

instance : IsProbabilityMeasure (stream r) := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi fun _ => die r))

/-- The first labels of the sequence. -/
def first (n : ℕ) (L : Stream r) (i : Fin n) : Fin (r + 1) := L i

theorem first_meas (n : ℕ) : Measurable (first (r := r) n) := measurable_pi_lambda _ fun i => measurable_pi_apply (i:ℕ)

theorem first_law (n : ℕ) : (stream r).map (first n) = Measure.pi fun _ : Fin n => die r := by
  refine (Measure.pi_eq fun s hs => ?_).symm
  rw [Measure.map_apply (first_meas n) (MeasurableSet.univ_pi hs)]
  let t (i : ℕ) : Set (Fin (r + 1)) := if h : i < n then s ⟨i, h⟩ else univ
  have e : first n ⁻¹' (univ.pi s) = Set.pi (Finset.range n : Set ℕ) t := by
    ext L
    simp only [mem_preimage, Set.mem_pi, mem_univ, true_imp_iff, Finset.coe_range, mem_Iio]
    constructor
    · intro h i hi
      simp only [t, dif_pos hi]; exact h ⟨i, hi⟩
    · intro h i
      have := h i i.2
      simp only [t, dif_pos i.2] at this
      exact this
  rw [e, stream, Measure.infinitePi_pi _ fun i _ => MeasurableSet.of_discrete, ← Fin.prod_univ_eq_prod_range (fun i => die r (t i)) n]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [t, dif_pos i.2]

/-- The number of times a label occurs. -/
def occurs {n : ℕ} (l : Fin n → Fin (r + 1)) (a : Fin (r + 1)) : ℕ := (Finset.univ.filter fun i => l i = a).card

theorem freq_ae : ∀ᵐ L ∂(stream r), ∀ a, Tendsto (fun n : ℕ => (occurs (first n L) a : ℝ) / n) atTop (𝓝 ((r:ℝ) + 1)⁻¹) := by
  refine ae_all_iff.mpr fun a => ?_
  let g (x : Fin (r + 1)) : ℝ := if x = a then 1 else 0
  have hg : Measurable g := Measurable.of_discrete
  let Y (i : ℕ) (L : Stream r) : ℝ := g (L i)
  have hind : iIndepFun Y (stream r) := iIndepFun_infinitePi (P := fun _ : ℕ => die r) (X := fun _ => g) fun _ => hg
  have hid (i : ℕ) : IdentDistrib (Y i) (Y 0) (stream r) (stream r) := by
    have h (i : ℕ) : (stream r).map (Y i) = (die r).map g := by
      have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => die r) i).map_eq
      have h2 : Y i = g ∘ fun L : Stream r => L i := rfl
      rw [h2, ← Measure.map_map hg (measurable_pi_apply i)]
      exact congrArg _ h1
    exact ⟨(hg.comp (measurable_pi_apply i)).aemeasurable, (hg.comp (measurable_pi_apply 0)).aemeasurable, (h i).trans (h 0).symm⟩
  have hint : Integrable (Y 0) (stream r) := by
    refine Integrable.mono' (integrable_const (1:ℝ)) (hg.comp (measurable_pi_apply 0)).aestronglyMeasurable (Eventually.of_forall fun L => ?_)
    show ‖g (L 0)‖ ≤ 1
    simp only [g]; split_ifs <;> simp
  have hmean : ∫ L, Y 0 L ∂(stream r) = ((r:ℝ) + 1)⁻¹ := by
    have h1 := (measurePreserving_eval_infinitePi (fun _ : ℕ => die r) 0).map_eq
    have h2 : ∫ L, Y 0 L ∂(stream r) = ∫ x, g x ∂(die r) := by
      rw [← h1, integral_map (measurable_pi_apply 0).aemeasurable hg.aestronglyMeasurable]; rfl
    have h3 : g = indicator {a} fun _ => (1:ℝ) := by ext x; simp [g, indicator]
    rw [h2, h3, integral_indicator_const _ (MeasurableSet.singleton a), measureReal_def, die_single, smul_eq_mul, mul_one,
      ENNReal.toReal_inv, ENNReal.toReal_add (ENNReal.natCast_ne_top r) ENNReal.one_ne_top]
    simp
  have h := strong_law_ae_real Y hint (fun i j hij => hind.indepFun hij) hid
  rw [hmean] at h
  filter_upwards [h] with L hL
  refine hL.congr fun n => ?_
  congr 1
  rw [occurs, Finset.card_filter]
  push_cast
  exact (Fin.sum_univ_eq_sum_range (fun i => g (L i)) n).symm

/-- Two laws with a large common part are close. -/
theorem W2sq_common {T : Type*} [MeasurableSpace T] [PseudoEMetricSpace T] [OpensMeasurableSpace T] [SecondCountableTopology T]
    (ρ a b : Measure T) [IsFiniteMeasure ρ] [IsFiniteMeasure a] [IsFiniteMeasure b] (hm : a univ = b univ) {D : ℝ≥0∞}
    (hD : ∀ᵐ x ∂a, ∀ᵐ y ∂b, edist x y ^ 2 ≤ D) : W2sq (ρ + a) (ρ + b) ≤ D * a univ := by
  have hdiag : Measurable fun x : T => (x, x) := measurable_id.prodMk measurable_id
  have h0 : ∫⁻ p, edist p.1 p.2 ^ 2 ∂(ρ.map fun x => (x, x)) = 0 := by
    rw [lintegral_map measurable_sqdist hdiag]; simp
  have m1 : (ρ.map fun x => (x, x)).map Prod.fst = ρ := by rw [Measure.map_map measurable_fst hdiag]; exact Measure.map_id
  have m2 : (ρ.map fun x => (x, x)).map Prod.snd = ρ := by rw [Measure.map_map measurable_snd hdiag]; exact Measure.map_id
  rcases eq_or_ne (a univ) 0 with h | h
  · have ha : a = 0 := Measure.measure_univ_eq_zero.mp h
    have hb : b = 0 := Measure.measure_univ_eq_zero.mp (hm ▸ h)
    rw [ha, hb, add_zero]
    refine (W2sq_le ⟨m1, m2⟩).trans ?_
    rw [h0]; exact zero_le
  · have hfin : a univ ≠ ⊤ := measure_ne_top a univ
    let π : Measure (T × T) := (ρ.map fun x => (x, x)) + (a univ)⁻¹ • a.prod b
    have c1 : π.map Prod.fst = ρ + a := by
      rw [Measure.map_add _ _ measurable_fst, m1, Measure.map_smul, Measure.map_fst_prod, smul_smul, ← hm, ENNReal.inv_mul_cancel h hfin, one_smul]
    have c2 : π.map Prod.snd = ρ + b := by
      rw [Measure.map_add _ _ measurable_snd, m2, Measure.map_smul, Measure.map_snd_prod, smul_smul, ENNReal.inv_mul_cancel h hfin, one_smul]
    refine (W2sq_le ⟨c1, c2⟩).trans ?_
    rw [lintegral_add_measure, h0, zero_add, lintegral_smul_measure, smul_eq_mul, lintegral_prod _ measurable_sqdist.aemeasurable]
    have h1 : ∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂b ∂a ≤ D * a univ * a univ := by
      calc ∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂b ∂a ≤ ∫⁻ _, D * a univ ∂a := by
            refine lintegral_mono_ae ?_
            filter_upwards [hD] with x hx
            refine (lintegral_mono_ae hx).trans (le_of_eq ?_)
            rw [lintegral_const, hm]
        _ = _ := lintegral_const _
    calc (a univ)⁻¹ * ∫⁻ x, ∫⁻ y, edist x y ^ 2 ∂b ∂a ≤ (a univ)⁻¹ * (D * a univ * a univ) := by gcongr
      _ = D * a univ * ((a univ)⁻¹ * a univ) := by ring
      _ = D * a univ := by rw [ENNReal.inv_mul_cancel h hfin, mul_one]

/-- A combination of point masses at the marks. -/
def atoms (w : Fin (r + 1) → ℝ≥0∞) : Measure (Ev (r + 1)) := ∑ a, w a • Measure.dirac (tag a)

theorem atoms_univ (w : Fin (r + 1) → ℝ≥0∞) : atoms w univ = ∑ a, w a := by
  simp [atoms, Measure.finsetSum_apply]

theorem atoms_add (v w : Fin (r + 1) → ℝ≥0∞) : atoms (fun a => v a + w a) = atoms v + atoms w := by
  simp only [atoms, add_smul, Finset.sum_add_distrib]

theorem atoms_ae {w : Fin (r + 1) → ℝ≥0∞} {p : Ev (r + 1) → Prop} (h : ∀ a, p (tag a)) : ∀ᵐ x ∂(atoms w), p x := by
  rw [ae_iff, atoms, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [Measure.smul_apply, Measure.dirac_apply]
  simp [h a]

theorem coin_atoms : coin r = atoms fun _ => ((r:ℝ≥0∞) + 1)⁻¹ := by rw [coin, atoms, Finset.smul_sum]

theorem emp_atoms {n : ℕ} (l : Fin n → Fin (r + 1)) : emp (tags l) = atoms fun a => (n:ℝ≥0∞)⁻¹ * occurs l a := by
  rw [emp, atoms, Fintype.card_fin]
  have h : ∑ i, Measure.dirac (tags l i) = ∑ a, (occurs l a : ℝ≥0∞) • Measure.dirac (tag a) := by
    rw [← Finset.sum_fiberwise (s := Finset.univ) (g := l)]
    refine Finset.sum_congr rfl fun a _ => ?_
    have h1 : ∀ i ∈ Finset.univ.filter fun i => l i = a, Measure.dirac (tags l i) = Measure.dirac (tag a) := by
      intro i hi; rw [tags, (Finset.mem_filter.mp hi).2]
    rw [Finset.sum_congr rfl h1, Finset.sum_const, occurs, ← Nat.cast_smul_eq_nsmul ℝ≥0∞]
  rw [h, Finset.smul_sum]
  simp only [smul_smul]

/-- **The marks of typical labels converge in quadratic transport distance.** -/
theorem marks_close {n : ℕ → ℕ} [∀ k, NeZero (n k)] (hn : Tendsto n atTop atTop) {L : Stream r}
    (hL : ∀ a, Tendsto (fun n : ℕ => (occurs (first n L) a : ℝ) / n) atTop (𝓝 ((r:ℝ) + 1)⁻¹)) :
    Tendsto (fun k => W2 (emp (tags (first (n k) L))) (coin r)) atTop (𝓝 0) := by
  set q : ℝ≥0∞ := ((r:ℝ≥0∞) + 1)⁻¹ with hq
  let f (m : ℕ) (a : Fin (r + 1)) : ℝ≥0∞ := (m:ℝ≥0∞)⁻¹ * occurs (first m L) a
  have hqr : q = ENNReal.ofReal ((r:ℝ) + 1)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_add (Nat.cast_nonneg r) zero_le_one, ENNReal.ofReal_natCast, ENNReal.ofReal_one]
  have hf (a : Fin (r + 1)) : Tendsto (fun k => f (n k) a) atTop (𝓝 q) := by
    have h1 := ENNReal.tendsto_ofReal ((hL a).comp hn)
    rw [← hqr] at h1
    refine h1.congr fun k => ?_
    have hk : (0:ℝ) < n k := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (n k))
    rw [Function.comp_apply, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hk, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have hfin (m : ℕ) [NeZero m] (a : Fin (r + 1)) : f m a ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (by exact_mod_cast NeZero.ne m)) (ENNReal.natCast_ne_top _)
  have hqfin : q ≠ ⊤ := by rw [hqr]; exact ENNReal.ofReal_ne_top
  have hexc : Tendsto (fun k => ∑ a, (f (n k) a - q)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun k => ∑ a, (f (n k) a - q)) atTop (𝓝 (∑ _a : Fin (r + 1), (q - q))) :=
      tendsto_finsetSum _ fun a _ => ENNReal.Tendsto.sub (hf a) tendsto_const_nhds (Or.inr hqfin)
    simpa using h1
  have hbound (k : ℕ) : W2sq (emp (tags (first (n k) L))) (coin r) ≤ 4 * ∑ a, (f (n k) a - q) := by
    have e1 : emp (tags (first (n k) L)) = atoms (fun a => min (f (n k) a) q) + atoms fun a => f (n k) a - q := by
      rw [emp_atoms, ← atoms_add]
      exact congrArg atoms (funext fun a => ((add_comm _ _).trans (tsub_add_min (a := f (n k) a) (b := q))).symm)
    have e2 : coin r = atoms (fun a => min (f (n k) a) q) + atoms fun a => q - f (n k) a := by
      rw [coin_atoms, ← atoms_add]
      exact congrArg atoms (funext fun a => ((add_comm _ _).trans ((congrArg (q - f (n k) a + ·) (min_comm _ _)).trans (tsub_add_min (a := q) (b := f (n k) a)))).symm)
    have fin (w : Fin (r + 1) → ℝ≥0∞) (hw : ∀ a, w a ≠ ⊤) : IsFiniteMeasure (atoms w) :=
      ⟨by rw [atoms_univ]; exact ENNReal.sum_lt_top.mpr fun a _ => lt_top_iff_ne_top.mpr (hw a)⟩
    have := fin (fun a => min (f (n k) a) q) fun a => ne_top_of_le_ne_top hqfin (min_le_right _ _)
    have := fin (fun a => f (n k) a - q) fun a => ne_top_of_le_ne_top (hfin _ a) tsub_le_self
    have := fin (fun a => q - f (n k) a) fun a => ne_top_of_le_ne_top hqfin tsub_le_self
    have p1 : (emp (tags (first (n k) L))) univ = 1 := measure_univ
    have p2 : (coin r) univ = 1 := measure_univ
    rw [e1, Measure.add_apply] at p1
    rw [e2, Measure.add_apply] at p2
    have hm : (atoms fun a => f (n k) a - q) univ = (atoms fun a => q - f (n k) a) univ :=
      (ENNReal.add_right_inj (measure_ne_top (atoms fun a => min (f (n k) a) q) univ)).mp (p1.trans p2.symm)
    rw [e1, e2]
    refine (W2sq_common _ _ _ hm (D := 4) (atoms_ae fun a => atoms_ae fun b => ?_)).trans (le_of_eq (by rw [atoms_univ]))
    have h1 : dist (tag a) (tag b) ≤ 2 := by
      rw [dist_eq_norm]; exact (norm_sub_le _ _).trans (by rw [tag_norm, tag_norm]; norm_num)
    calc edist (tag a) (tag b) ^ 2 ≤ (ENNReal.ofReal 2) ^ 2 := by rw [edist_dist]; gcongr
      _ = 4 := by rw [← ENNReal.ofReal_pow (by norm_num)]; norm_num
  have h1 : Tendsto (fun k => 4 * ∑ a, (f (n k) a - q)) atTop (𝓝 0) := by
    have := ENNReal.Tendsto.const_mul (a := 4) hexc (Or.inr (by norm_num)); simpa using this
  have h2 := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ => bot_le) hbound
  have h3 := h2.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h3
  exact h3
end Multi
#print axioms Multi.first_law
#print axioms Multi.freq_ae
#print axioms Multi.marks_close
