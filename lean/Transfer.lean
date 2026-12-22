import Extract
import Bands.RowCorrection
/-! A frame whose sample is close to a law on the cones gives targets on the cones with small total error
and little energy on small sets. The correction of every row then fits a slightly smaller margin. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} (Δ : Simplex r)

/-- The law sits on the cones of its marks. -/
theorem Supported.on {W : Systems r (coin r)} {u t : ℝ} {ν : ProbabilityMeasure (Joint (Ev (r + 1)) r)} (h : Supported Δ W u t ν) :
    ∀ᵐ x ∂(ν : Measure (Joint (Ev (r + 1)) r)), ∃ i, x.fst = tag i ∧ x.snd ∈ Δ.cone i t := by
  have h1 := (h.prices (unitSched r)).trans_lt ENNReal.ofReal_lt_top
  simp only [System.least, iInf_lt_iff] at h1
  obtain ⟨D, ⟨hD, _, h3⟩, _⟩ := h1
  set Y := W.sys (unitSched r)
  have hB1 : Measurable (Y.B (unitSched r).m) := (Y.adapted (unitSched r).m (Nat.cast_nonneg _) le_rfl).mono (Y.F.le _) le_rfl
  have hD1 : Measurable D := hD.mono (Y.F.le _) le_rfl
  have hM1 : Measurable Y.mark := Y.mark_meas.mono (Y.F.le _) le_rfl
  have hmeas : Measurable fun ω => (toLp 2 (Y.mark ω, Y.B (unitSched r).m ω + u • D ω) : Joint (Ev (r + 1)) r) :=
    (WithLp.prod_continuous_toLp 2 _ (Ev r)).measurable.comp (hM1.prodMk (hB1.add (hD1.const_smul u)))
  have hmark : ∀ᵐ x ∂(ν : Measure (Joint (Ev (r + 1)) r)), ∃ i, x.fst = tag i := by
    rw [← h3]
    refine (ae_map_iff hmeas.aemeasurable ?_).mpr (mark_tag Y)
    have e : {x : Joint (Ev (r + 1)) r | ∃ i, x.fst = tag i} = ⋃ i, {x | x.fst = tag i} := by ext x; simp
    rw [e]
    exact MeasurableSet.iUnion fun i => ((WithLp.prod_continuous_ofLp 2 _ _).fst.measurable (measurableSet_singleton (tag i)))
  have hint : Integrable (prize Δ t) (ν : Measure (Joint (Ev (r + 1)) r)) := (prize_BL Δ t).integrable _
  have hneg : 0 ≤ᵐ[(ν : Measure (Joint (Ev (r + 1)) r))] fun x => -prize Δ t x := by
    filter_upwards [hmark] with x ⟨i, hi⟩
    have e : x = toLp 2 (tag i, x.snd) := by rw [← hi]; rfl
    rw [e, prize_tag, neg_neg]; exact chip_nonneg Δ t i _
  have h5 := (integral_eq_zero_iff_of_nonneg_ae hneg hint.neg).mp (by rw [integral_neg, h.cones, neg_zero])
  filter_upwards [hmark, h5] with x ⟨i, hi⟩ h6
  have e : x = toLp 2 (tag i, x.snd) := by rw [← hi]; rfl
  rw [e, prize_tag, neg_neg] at h6
  exact ⟨i, hi, (chip_zero Δ).mp h6⟩

section Couple
variable {T : Type*} [MeasurableSpace T] [PseudoMetricSpace T] [OpensMeasurableSpace T] [SecondCountableTopology T]
  {ι : Type*} [Fintype ι] [Nonempty ι]

/-- A pointwise comparison along a coupling gives a comparison of averages. -/
theorem transfer {w : ι → T} {ν : Measure T} {π : Measure (T × T)} (h : Couples π (emp w) ν) {e : ℝ} (he : 0 ≤ e)
    (hπ : ∫⁻ p, edist p.1 p.2 ^ 2 ∂π ≤ ENNReal.ofReal e) {f g : T → ℝ} (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hg : Integrable g ν) (hgm : Measurable g) {K : ℝ} (hK : 0 ≤ K)
    (H : ∀ᵐ p ∂π, f p.1 ≤ K * dist p.1 p.2 ^ 2 + g p.2) :
    (Fintype.card ι : ℝ)⁻¹ * ∑ i, f (w i) ≤ K * e + ∫ x, g x ∂ν := by
  have hcard : (0:ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h1 : ∫⁻ x, ENNReal.ofReal (f x) ∂(emp w) = ENNReal.ofReal ((Fintype.card ι : ℝ)⁻¹ * ∑ i, f (w i)) := by
    rw [lintegral_emp _ hf.ennreal_ofReal, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hcard, ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg fun i _ => hf0 _]
  have h2 : ∫⁻ x, ENNReal.ofReal (f x) ∂(emp w) = ∫⁻ p, ENNReal.ofReal (f p.1) ∂π := by
    rw [← h.1, lintegral_map hf.ennreal_ofReal measurable_fst]
  have h3 : ∫⁻ p, ENNReal.ofReal (g p.2) ∂π = ENNReal.ofReal (∫ x, g x ∂ν) := by
    rw [ofReal_integral_eq_lintegral_ofReal hg (Eventually.of_forall hg0), ← h.2, lintegral_map hgm.ennreal_ofReal measurable_snd]
  have h4 : ∫⁻ p, ENNReal.ofReal (f p.1) ∂π ≤ ENNReal.ofReal (K * e + ∫ x, g x ∂ν) := by
    calc ∫⁻ p, ENNReal.ofReal (f p.1) ∂π ≤ ∫⁻ p, (ENNReal.ofReal K * edist p.1 p.2 ^ 2 + ENNReal.ofReal (g p.2)) ∂π := by
          refine lintegral_mono_ae ?_
          filter_upwards [H] with p hp
          refine (ENNReal.ofReal_le_ofReal hp).trans (le_of_eq ?_)
          rw [ENNReal.ofReal_add (by positivity) (hg0 _), ENNReal.ofReal_mul hK, ENNReal.ofReal_pow dist_nonneg, ← edist_dist]
      _ = ENNReal.ofReal K * ∫⁻ p, edist p.1 p.2 ^ 2 ∂π + ENNReal.ofReal (∫ x, g x ∂ν) := by
          rw [lintegral_add_left (measurable_sqdist.const_mul _), lintegral_const_mul _ measurable_sqdist, h3]
      _ ≤ ENNReal.ofReal K * ENNReal.ofReal e + ENNReal.ofReal (∫ x, g x ∂ν) := by gcongr
      _ = _ := by rw [← ENNReal.ofReal_mul hK, ← ENNReal.ofReal_add (mul_nonneg hK he) (integral_nonneg_of_ae (Eventually.of_forall hg0))]
  rw [← h2, h1] at h4
  exact (ENNReal.ofReal_le_ofReal_iff (add_nonneg (mul_nonneg hK he) (integral_nonneg_of_ae (Eventually.of_forall hg0)))).mp h4
/-- The first point of a coupling is one of the observations. -/
theorem coupled_mem [MeasurableSingletonClass T] {w : ι → T} {ν : Measure T} {π : Measure (T × T)} (h : Couples π (emp w) ν) :
    ∀ᵐ p ∂π, ∃ i, p.1 = w i := by
  refine ae_of_ae_map measurable_fst.aemeasurable (p := fun x => ∃ i, x = w i) ?_
  have hs : MeasurableSet {x | ∃ i, x = w i} := by
    have : {x | ∃ i, x = w i} = range w := by ext x; simp [eq_comm]
    rw [this]; exact (finite_range w).measurableSet
  rw [h.1, emp]
  refine Measure.ae_smul_measure ?_ _
  rw [ae_iff, Measure.finsetSum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  have h2 : (Measure.dirac (w i)) {x | ∃ i, x = w i}ᶜ = 0 := by
    rw [Measure.dirac_apply' _ hs.compl]
    exact indicator_of_notMem (by simp) _
  exact h2
end Couple

/-- The nearest point on the cone of the mark, for one observation. -/
def aim (t : ℝ) (x : Joint (Ev (r + 1)) r) : Ev r := Δ.near t (lab x.fst) x.snd

/-- The displacement to that point. -/
def slip (t : ℝ) (x : Joint (Ev (r + 1)) r) : Ev r := Δ.push t (lab x.fst) x.snd

theorem pair_meas : Measurable fun x : Joint (Ev (r + 1)) r => (x.fst, x.snd) := (WithLp.prod_continuous_ofLp 2 _ _).measurable

theorem slip_meas (t : ℝ) : Measurable (slip Δ t) := by
  have h : Measurable fun p : Ev (r + 1) × Ev r => Δ.push t (lab p.1) p.2 := label_meas fun _ => Δ.push_cont.measurable
  have e : slip Δ t = (fun p : Ev (r + 1) × Ev r => Δ.push t (lab p.1) p.2) ∘ fun x : Joint (Ev (r + 1)) r => (x.fst, x.snd) := rfl
  rw [e]; exact h.comp pair_meas

theorem aim_meas (t : ℝ) : Measurable (aim Δ t) := by
  have h : Measurable fun p : Ev (r + 1) × Ev r => Δ.near t (lab p.1) p.2 := label_meas fun _ => Δ.near_cont.measurable
  have e : aim Δ t = (fun p : Ev (r + 1) × Ev r => Δ.near t (lab p.1) p.2) ∘ fun x : Joint (Ev (r + 1)) r => (x.fst, x.snd) := rfl
  rw [e]; exact h.comp pair_meas

theorem dist_parts (x y : Joint (Ev (r + 1)) r) : ‖x.fst - y.fst‖ ≤ dist x y ∧ ‖x.snd - y.snd‖ ≤ dist x y := by
  rw [WithLp.prod_dist_eq_of_L2, dist_eq_norm, dist_eq_norm]
  constructor
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  · exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))

/-- **Targets on the cones.** -/
theorem targets {t : ℝ} {ν : ProbabilityMeasure (Joint (Ev (r + 1)) r)}
    (h2 : ∫⁻ x, edist x 0 ^ 2 ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≠ ⊤)
    (hν : ∀ᵐ x ∂(ν : Measure (Joint (Ev (r + 1)) r)), ∃ i, x.fst = tag i ∧ x.snd ∈ Δ.cone i t) {δ κ : ℝ} (hδ : 0 < δ) (hκ : 0 < κ) :
    ∃ η > 0, ∃ ε > 0, ∀ (n d : ℕ) [NeZero n] (l : Fin n → Fin (r + 1)) (X : Fin n → Fin d → ℝ) (U : Matrix (Fin d) (Fin r) ℝ),
      W2 (emp (sample (tags l) U X)) (ν : Measure (Joint (Ev (r + 1)) r)) < ENNReal.ofReal ε →
        ∑ i, ‖Δ.push t (l i) (toLp 2 (Uᵀ *ᵥ X i))‖ ^ 2 ≤ δ * n ∧
        ∀ I : Finset (Fin n), (I.card : ℝ) ≤ η * n → ∑ i ∈ I, ‖Δ.near t (l i) (toLp 2 (Uᵀ *ᵥ X i))‖ ^ 2 ≤ κ * n := by
  set δ₁ := min δ (κ / 64) with hδ₁
  have hδ0 : 0 < δ₁ := lt_min hδ (by positivity)
  obtain ⟨M, hM, hM1⟩ := outer_small h2 (show 0 < δ₁ / 6 by positivity)
  obtain ⟨R', hR', hR1⟩ := outer_small h2 (show 0 < κ / 8 by positivity)
  set K := 3 + 3 * t ^ 2 + 3 * M ^ 2 with hK
  have hK0 : 0 < K := by positivity
  set e := min (δ₁ / (2 * K)) (κ / 64) with he
  have he0 : 0 < e := lt_min (by positivity) (by positivity)
  have he1 : K * e ≤ δ₁ / 2 := by
    have := min_le_left (δ₁ / (2 * K)) (κ / 64)
    calc K * e ≤ K * (δ₁ / (2 * K)) := mul_le_mul_of_nonneg_left this hK0.le
      _ = δ₁ / 2 := by field_simp
  have he2 : e ≤ κ / 64 := min_le_right _ _
  set R := 2 * R' with hR
  refine ⟨κ / (2 * (R ^ 2 + 1)), by positivity, √e, Real.sqrt_pos.mpr he0, fun n d _ l X U hW => ?_⟩
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  set w := sample (tags l) U X with hw
  have hW2 : W2sq (emp w) (ν : Measure (Joint (Ev (r + 1)) r)) < ENNReal.ofReal e := by
    rw [← W2_sq, ← Real.sq_sqrt he0.le, ENNReal.ofReal_pow (Real.sqrt_nonneg _)]
    exact ENNReal.pow_lt_pow_left two_ne_zero hW
  simp only [W2sq, iInf_lt_iff] at hW2
  obtain ⟨π, hπ, hcost⟩ := hW2
  have hfst : ∀ᵐ p ∂π, ∃ i, p.1 = w i := coupled_mem hπ
  have hsnd : ∀ᵐ p ∂π, ∃ i, p.2.fst = tag i ∧ p.2.snd ∈ Δ.cone i t :=
    ae_of_ae_map measurable_snd.aemeasurable (p := fun x : Joint (Ev (r + 1)) r => ∃ i, x.fst = tag i ∧ x.snd ∈ Δ.cone i t) (by rw [hπ.2]; exact hν)
  have hlab (i : Fin n) : lab (w i).fst = l i := lab_tag (l i)
  have hmiss (i : Fin n) : slip Δ t (w i) = Δ.push t (l i) (toLp 2 (Uᵀ *ᵥ X i)) := by rw [slip, hlab]; rfl
  have haim (i : Fin n) : aim Δ t (w i) = Δ.near t (l i) (toLp 2 (Uᵀ *ᵥ X i)) := by rw [aim, hlab]; rfl
  have hpt : ∀ᵐ p ∂π, ‖slip Δ t p.1‖ ^ 2 ≤ K * dist p.1 p.2 ^ 2 + 3 * Transport.excess M ‖p.2.snd‖ := by
    filter_upwards [hfst, hsnd] with p ⟨i, hi⟩ ⟨j, hj, hj2⟩
    have h5 := dist_parts p.1 p.2
    have h6 : p.1.fst = tag (l i) := by rw [hi]; rfl
    rw [h6, hj] at h5
    have h7 : lab p.1.fst = l i := by rw [h6, lab_tag]
    rw [slip, h7]
    exact push_pair_sq Δ t (l i) j hj2 h5.2 h5.1
  have hex0 (M : ℝ) (x : ℝ) : 0 ≤ Transport.excess M x := (cut_le M x).1
  have hexm (M : ℝ) : Measurable fun x : Joint (Ev (r + 1)) r => Transport.excess M ‖x.snd‖ := (cut_meas M).comp snd_cont.norm.measurable
  have a1 := transfer hπ he0.le hcost.le ((slip_meas Δ t).norm.pow_const 2) (fun _ => sq_nonneg _)
    (g := fun x => 3 * Transport.excess M ‖x.snd‖) (fun x => mul_nonneg (by norm_num) (hex0 _ _)) ((outer_int h2 M).const_mul 3) ((hexm M).const_mul 3) hK0.le hpt
  rw [integral_const_mul, Fintype.card_fin] at a1
  have a2 : (n:ℝ)⁻¹ * ∑ i, ‖slip Δ t (w i)‖ ^ 2 ≤ δ₁ := by
    refine a1.trans ?_
    have : ∫ x, Transport.excess M ‖x.snd‖ ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≤ δ₁ / 6 := hM1
    linarith
  have a3 : ∑ i, ‖slip Δ t (w i)‖ ^ 2 ≤ δ₁ * n := by rwa [inv_mul_le_iff₀ hn, mul_comm] at a2
  have hpt2 : ∀ᵐ p ∂π, Transport.excess R ‖aim Δ t p.1‖ ≤
      (8 * K + 8) * dist p.1 p.2 ^ 2 + (24 * Transport.excess M ‖p.2.snd‖ + 2 * Transport.excess (R / 2) ‖p.2.snd‖) := by
    filter_upwards [hpt] with p hp
    have h5 := near_excess Δ t (lab p.1.fst) p.1.snd p.2.snd (R := R) (dist_parts p.1 p.2).2
    rw [slip] at hp
    rw [aim]
    linarith
  have b1 := transfer hπ he0.le hcost.le ((cut_meas R).comp (aim_meas Δ t).norm) (fun _ => hex0 _ _)
    (g := fun x => 24 * Transport.excess M ‖x.snd‖ + 2 * Transport.excess (R / 2) ‖x.snd‖)
    (fun x => add_nonneg (mul_nonneg (by norm_num) (hex0 _ _)) (mul_nonneg (by norm_num) (hex0 _ _)))
    (((outer_int h2 M).const_mul 24).add ((outer_int h2 (R / 2)).const_mul 2)) (((hexm M).const_mul 24).add ((hexm (R / 2)).const_mul 2)) (by positivity) hpt2
  rw [integral_add ((outer_int h2 M).const_mul 24) ((outer_int h2 (R / 2)).const_mul 2), integral_const_mul, integral_const_mul, Fintype.card_fin] at b1
  have hRR : R / 2 = R' := by rw [hR]; ring
  have b2 : (n:ℝ)⁻¹ * ∑ i, Transport.excess R ‖aim Δ t (w i)‖ ≤ κ / 2 := by
    refine b1.trans ?_
    have c1 : ∫ x, Transport.excess M ‖x.snd‖ ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≤ δ₁ / 6 := hM1
    have c2 : ∫ x, Transport.excess (R / 2) ‖x.snd‖ ∂(ν : Measure (Joint (Ev (r + 1)) r)) ≤ κ / 8 := by rw [hRR]; exact hR1
    have c3 : δ₁ ≤ κ / 64 := min_le_right _ _
    linarith
  have b3 : ∑ i, Transport.excess R ‖aim Δ t (w i)‖ ≤ κ / 2 * n := by rwa [inv_mul_le_iff₀ hn, mul_comm] at b2
  constructor
  · calc _ = ∑ i, ‖slip Δ t (w i)‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [hmiss]
      _ ≤ δ₁ * n := a3
      _ ≤ δ * n := mul_le_mul_of_nonneg_right (min_le_left _ _) hn.le
  · intro I hI
    calc _ = ∑ i ∈ I, ‖aim Δ t (w i)‖ ^ 2 := Finset.sum_congr rfl fun i _ => by rw [haim]
      _ ≤ ∑ i ∈ I, (R ^ 2 + Transport.excess R ‖aim Δ t (w i)‖) := Finset.sum_le_sum fun i _ => (Transport.Entry.pieces (norm_nonneg _)).2
      _ = I.card * R ^ 2 + ∑ i ∈ I, Transport.excess R ‖aim Δ t (w i)‖ := by rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ κ / (2 * (R ^ 2 + 1)) * n * R ^ 2 + κ / 2 * n := by
          refine add_le_add (mul_le_mul_of_nonneg_right hI (sq_nonneg _)) ((Finset.sum_le_univ_sum_of_nonneg fun i => hex0 _ _).trans b3)
      _ ≤ κ * n := by
          have : κ / (2 * (R ^ 2 + 1)) * R ^ 2 ≤ κ / 2 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
          nlinarith

/-- Rows near the targets fit a smaller margin. -/
theorem cone_near {s t : ℝ} {i : Fin (r + 1)} {y z : Ev r} (hy : y ∈ Δ.cone i t) (h : √2 * ‖z - y‖ ≤ t - s) : z ∈ Δ.cone i s := by
  intro j hj
  have h1 := hy j hj
  have h2 : ⟪z, Δ.dir i j⟫ = ⟪y, Δ.dir i j⟫ + ⟪z - y, Δ.dir i j⟫ := by rw [← inner_add_left]; congr 1; abel
  have h3 := (abs_le.mp (abs_real_inner_le_norm (z - y) (Δ.dir i j))).1
  rw [Δ.dir_norm hj] at h3
  rw [h2]; linarith

/-- **Every row on the good event.** -/
theorem every {n d : ℕ} [NeZero n] {X : Fin n → Fin d → ℝ} {a η c₀ δ γ C K s t : ℝ}
    (hE : Band.Corrects (X : Matrix (Fin n) (Fin d) ℝ) r a η c₀ δ γ C K) (hδ : 0 ≤ δ) (ha : √2 * (2 * a) ≤ t - s)
    (l : Fin n → Fin (r + 1)) {U : Matrix (Fin d) (Fin r) ℝ} (hU : Uᵀ * U = 1)
    (h1 : ∑ i, ‖Δ.push t (l i) (toLp 2 (Uᵀ *ᵥ X i))‖ ^ 2 ≤ δ ^ 2 * n)
    (h2 : ∀ I : Finset (Fin n), (I.card : ℝ) ≤ η * n → ∑ i ∈ I, ‖Δ.near t (l i) (toLp 2 (Uᵀ *ᵥ X i))‖ ^ 2 ≤ c₀ ^ 2 * n) :
    ∃ V : Matrix (Fin d) (Fin r) ℝ, Vᵀ * V = 1 ∧ ∀ i, (toLp 2 (Vᵀ *ᵥ X i) : Ev r) ∈ Δ.cone (l i) s := by
  let A : Matrix (Fin n) (Fin d) ℝ := X
  let Y : Matrix (Fin n) (Fin r) ℝ := fun i j => Δ.near t (l i) (toLp 2 (Uᵀ *ᵥ X i)) j
  have hrow (V : Matrix (Fin d) (Fin r) ℝ) (i : Fin n) : Band.row (A * V - Y) i = toLp 2 (Vᵀ *ᵥ X i) - Δ.near t (l i) (toLp 2 (Uᵀ *ᵥ X i)) := by
    ext j
    show (A * V) i j - Y i j = (Vᵀ *ᵥ X i) j - _
    rw [Matrix.mul_apply]
    refine congrArg (· - Y i j) (Finset.sum_congr rfl fun k _ => ?_)
    exact mul_comm _ _
  open scoped Matrix.Norms.Frobenius in
  have hstart : ‖A * U - Y‖ ≤ δ * √n := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Band.norm_rows, mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) h1
    rw [hrow, Simplex.near, sub_add_cancel_left, norm_neg]
  obtain ⟨k, hk⟩ := exists_nat_ge (K * (Real.log n + 1))
  obtain ⟨b1, b2, _⟩ := hE Y U hU (fun I hI => by
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun i _ => ?_)) (h2 I hI)
    rw [EuclideanSpace.real_norm_sq_eq]) hstart k hk
  refine ⟨_, b1, fun i => cone_near Δ (Δ.near_mem (t := t) (l := l i) (toLp 2 (Uᵀ *ᵥ X i))) ?_⟩
  rw [← hrow]
  exact (mul_le_mul_of_nonneg_left (b2 i) (Real.sqrt_nonneg 2)).trans ha
end Multi
#print axioms Multi.Supported.on
#print axioms Multi.targets
#print axioms Multi.every
