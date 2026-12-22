import Discrete
import Access.Achieve
/-! Finite plans whose rows almost meet the margin of the label carried by the row seed. -/
open MeasureTheory ProbabilityTheory Matrix Filter Topology
open scoped ENNReal
set_option linter.unusedSectionVars false

namespace Access
open Exposure
namespace Frame
variable {r m w : ℕ} {S : ℕ → Matrix (Fin r) (Fin r) ℝ} (F : Frame r m w S) (hS : Schedule (m + 1) S)

include hS in
/-- Plans whose rows are close to the output of a frame, row by row. -/
theorem rows_near (hr : r ≤ w) {D : Input r (m + 1) → Fin r → ℝ}
    (h : D =ᵐ[inputs (m + 1) S] fun p => ∑ k ∈ Finset.range ((m + 1) * w), F.ψ k p • F.coeff k) (u : ℝ) {ε : ℝ}
    (hε : 0 < ε) : ∃ p : Plan r m w, Nonempty (Narrow p) ∧
      ∫⁻ x, ENNReal.ofReal ((p.row u x - (∑ j, (F.build x).2 j + u • D (F.build x))) ⬝ᵥ
        (p.row u x - (∑ j, (F.build x).2 j + u • D (F.build x)))) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal (ε ^ 2) := by
  obtain ⟨N, hN⟩ : ∃ N : ℝ, N = ((m + 1) * w : ℕ) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; exact Nat.cast_nonneg _
  obtain ⟨η, hη⟩ : ∃ η, η = ε / (1 + u ^ 2 * N) := ⟨_, rfl⟩
  have hpos : 0 < 1 + u ^ 2 * N := by positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : N * (u ^ 2 * η ^ 2) ≤ ε ^ 2 := by
    have e : ε = η * (1 + u ^ 2 * N) := by rw [hη]; field_simp
    rw [e, mul_pow]
    nlinarith [mul_nonneg (sq_nonneg u) hN0, sq_nonneg η,
      mul_nonneg (sq_nonneg η) (sq_nonneg (u ^ 2 * N)),
      mul_nonneg (sq_nonneg η) (mul_nonneg (sq_nonneg u) hN0)]
  obtain ⟨G, h1, h2, h3, h4, h5, h6⟩ := F.smooth hη0
  refine ⟨F.plan hS h1 h2 h3 h4 h5, ⟨F.narrow hS h1 h2 h3 h4 h5 hr⟩, ?_⟩
  have hae := (F.build_preserving hS).quasiMeasurePreserving.ae_eq_comp h
  have hint : ∀ k, Integrable (fun x => u ^ 2 * (G k x - F.ψ k x) ^ 2) (inputs (m + 1) S) :=
    fun k => (((h1 k).memLp _).sub (F.mem k)).integrable_sq.const_mul _
  have hsum : Measurable fun q => ENNReal.ofReal (∑ k ∈ Finset.range ((m + 1) * w),
      u ^ 2 * (G k q - F.ψ k q) ^ 2) := by
    refine (Finset.measurable_sum _ fun k _ => ?_).ennreal_ofReal
    exact (((h1 k).cont.continuous.measurable.sub (F.measurable_fun k)).pow_const 2).const_mul _
  have hrow : ∀ᵐ x ∂(datum ((m + 1) * w)), ((F.plan hS h1 h2 h3 h4 h5).row u x - (∑ j, (F.build x).2 j + u • D (F.build x))) ⬝ᵥ
      ((F.plan hS h1 h2 h3 h4 h5).row u x - (∑ j, (F.build x).2 j + u • D (F.build x))) ≤
      ∑ k ∈ Finset.range ((m + 1) * w), u ^ 2 * (G k (F.build x) - F.ψ k (F.build x)) ^ 2 := by
    filter_upwards [hae] with x hx
    have e2 : (F.plan hS h1 h2 h3 h4 h5).row u x =
        ∑ k : Fin ((m + 1) * w), (x.2 k + u * G k (F.build x)) • F.coeff k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      change (x.2 k + u * G k (F.build x)) •
        (if k.1 < (m + 1) * w then F.coeff k else 0) = _
      rw [if_pos k.2]
    have hx' : D (F.build x) =
        ∑ k : Fin ((m + 1) * w), F.ψ k (F.build x) • F.coeff k := by
      rw [← Finset.sum_range fun k => F.ψ k (F.build x) • F.coeff k]
      exact hx
    have e3 : (F.plan hS h1 h2 h3 h4 h5).row u x -
        (∑ j, (F.build x).2 j + u • D (F.build x)) =
        ∑ k ∈ Finset.range ((m + 1) * w),
          (u * (G k (F.build x) - F.ψ k (F.build x))) • F.coeff k := by
      rw [e2, F.sum_build, hx', Finset.smul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib, Finset.sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, ← add_smul, ← sub_smul]
      congr 1
      ring
    rw [e3]
    refine (frame_contract (F.coeff_frame hS) _).trans (le_of_eq ?_)
    exact Finset.sum_congr rfl fun k _ => by rw [mul_pow]
  refine (lintegral_mono_ae (hrow.mono fun x hx => ENNReal.ofReal_le_ofReal hx)).trans ?_
  rw [← lintegral_map hsum F.measurable_build, F.build_law hS,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_finsetSum _ fun k _ => hint k)
      (Eventually.of_forall fun x => Finset.sum_nonneg fun k _ => by positivity),
    integral_finsetSum _ fun k _ => hint k]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ hη1)
  calc _ ≤ ∑ _k ∈ Finset.range ((m + 1) * w), u ^ 2 * η ^ 2 := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (h6 k (Finset.mem_range.1 hk)) (sq_nonneg u)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, hN]
end Frame
end Access

noncomputable section
namespace Multi
open Projection.Law (Ev Mt)
open Access (Input inputs Schedule Delayed Datum datum Narrow)
open WithLp
variable {r : ℕ} (Δ : Simplex r)
local notation "𝕌" => unitInterval

theorem pick_meas {X F : Type*} [MeasurableSpace X] [MeasurableSpace F] {f : Fin (r + 1) → X → F} (h : ∀ l, Measurable (f l)) :
    Measurable fun p : 𝕌 × X => f (tint p.1) p.2 :=
  (measurable_from_prod_countable_right (f := fun p : Fin (r + 1) × X => f p.1 p.2) h).comp ((tint_meas.comp measurable_fst).prodMk measurable_snd)

/-- How far a row is from the margin of the label of its seed. -/
def lack (t : ℝ) (s : 𝕌) (x : Fin r → ℝ) : ℝ := ‖Δ.push t (tint s) (toLp 2 x)‖ ^ 2

theorem lack_nonneg (t : ℝ) (s : 𝕌) (x : Fin r → ℝ) : 0 ≤ lack Δ t s x := sq_nonneg _

theorem lack_meas (t : ℝ) : Measurable fun p : 𝕌 × (Fin r → ℝ) => lack Δ t p.1 p.2 :=
  pick_meas (f := fun l x => ‖Δ.push t l (toLp 2 x)‖ ^ 2) fun _ =>
    ((Δ.push_cont.comp (PiLp.continuous_toLp 2 _)).norm.pow 2).measurable

theorem lack_near (t : ℝ) (s : 𝕌) (x y : Fin r → ℝ) : lack Δ t s x ≤ 2 * lack Δ t s y + 2 * ((x - y) ⬝ᵥ (x - y)) := by
  have h1 := Δ.push_lip (t := t) (l := tint s) (toLp 2 x) (toLp 2 y)
  have h2 : ‖(toLp 2 x : Ev r) - toLp 2 y‖ ^ 2 = (x - y) ⬝ᵥ (x - y) := by
    rw [EuclideanSpace.norm_sq_eq]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs, sq]; rfl
  have h3 := norm_sub_norm_le (Δ.push t (tint s) (toLp 2 x)) (Δ.push t (tint s) (toLp 2 y))
  rw [← h2, lack, lack]
  have h4 : ‖Δ.push t (tint s) (toLp 2 x)‖ ≤ ‖Δ.push t (tint s) (toLp 2 y)‖ + ‖(toLp 2 x : Ev r) - toLp 2 y‖ := by linarith
  refine (pow_le_pow_left₀ (norm_nonneg _) h4 2).trans ?_
  nlinarith [sq_nonneg (‖Δ.push t (tint s) (toLp 2 y)‖ - ‖(toLp 2 x : Ev r) - toLp 2 y‖)]

/-- **Below the threshold some finite plan almost meets the margin.** -/
theorem sketch (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t < u ^ 2) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m w : ℕ) (p : Access.Plan r m w), Nonempty (Narrow p) ∧
      ∫⁻ x, ENNReal.ofReal (lack Δ t x.1 (p.row u x)) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal ε := by
  obtain ⟨m, S, E, hS, hE, hE1⟩ := reach Δ hr Z hu h (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw, F, hF⟩ := Access.frame_exists hS hE
  obtain ⟨p, hp, h1⟩ := F.rows_near hS hw hF u (show 0 < √(ε / 4) by positivity)
  refine ⟨m, w, p, hp, ?_⟩
  rw [Real.sq_sqrt (by positivity)] at h1
  let out (q : Input r (m + 1)) : Fin r → ℝ := ∑ j, q.2 j + u • E q
  have hout : Measurable out := by
    have := hE.meas
    unfold out; fun_prop
  have hm : Measurable fun q : Input r (m + 1) => ENNReal.ofReal (lack Δ t q.1 (out q)) :=
    ((lack_meas Δ t).comp (measurable_fst.prodMk hout)).ennreal_ofReal
  have h2 : ∫⁻ x, ENNReal.ofReal (lack Δ t x.1 (out (F.build x))) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal (ε / 4) := by
    have h3 := lintegral_map (μ := datum ((m + 1) * w)) hm F.measurable_build
    rw [F.build_law hS] at h3
    exact (le_of_eq h3.symm).trans hE1
  have hm1 : Measurable fun x : Datum ((m + 1) * w) => ENNReal.ofReal (lack Δ t x.1 (out (F.build x))) := hm.comp F.measurable_build
  calc ∫⁻ x, ENNReal.ofReal (lack Δ t x.1 (p.row u x)) ∂(datum ((m + 1) * w)) ≤
      ∫⁻ x, (2 * ENNReal.ofReal (lack Δ t x.1 (out (F.build x))) +
        2 * ENNReal.ofReal ((p.row u x - out (F.build x)) ⬝ᵥ (p.row u x - out (F.build x)))) ∂(datum ((m + 1) * w)) := by
        refine lintegral_mono fun x => ?_
        have h3 : 0 ≤ (p.row u x - out (F.build x)) ⬝ᵥ (p.row u x - out (F.build x)) := Finset.sum_nonneg fun i _ => mul_self_nonneg _
        have h4 := lack_nonneg Δ t x.1 (out (F.build x))
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (lack_near Δ t x.1 _ _)
    _ ≤ 2 * ENNReal.ofReal (ε / 4) + 2 * ENNReal.ofReal (ε / 4) := by
        rw [lintegral_add_left (hm1.const_mul 2), lintegral_const_mul _ hm1, lintegral_const_mul' _ _ (by simp)]
        gcongr
    _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1; ring
end Multi
#print axioms Multi.sketch
