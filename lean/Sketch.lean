import Core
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

theorem lack_eq (t : ℝ) (s : 𝕌) (x : Fin r → ℝ) : lack Δ t s x = ‖Δ.push t (tint s) (toLp 2 x)‖ ^ 2 := rfl

theorem dot_nn (x : Fin r → ℝ) : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- **Below the threshold some finite plan almost meets the margin**, and its rows have small energy far from the origin. -/
theorem sketch (hr : 0 < r) (Z : Paths r) {u t : ℝ} (hu : 0 < u) (h : deltaRes Δ hr Z t < u ^ 2) {c : ℝ} (hc : 0 < c) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ ε : ℝ, 0 < ε → ∃ (m w : ℕ) (p : Access.Plan r m w), Nonempty (Narrow p) ∧
      ∫⁻ x, ENNReal.ofReal (lack Δ t x.1 (p.row u x)) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal ε ∧
      ∫⁻ x, ENNReal.ofReal (Band.beyond R (p.row u x)) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal c := by
  obtain ⟨R, hR, hcore⟩ := core Δ hr Z hu h (show 0 < c / 4 by positivity)
  refine ⟨R, hR, fun ε hε => ?_⟩
  have hm : 0 < min (ε / 4) (c / 4) := by positivity
  obtain ⟨m, S, E, hS, hE, hE1, hE2⟩ := hcore _ hm
  obtain ⟨w, hw, F, hF⟩ := Access.frame_exists hS hE
  obtain ⟨p, hp, h1⟩ := F.rows_near hS hw hF u (Real.sqrt_pos.2 hm)
  refine ⟨m, w, p, hp, ?_⟩
  rw [Real.sq_sqrt hm.le] at h1
  let out (q : Input r (m + 1)) : Fin r → ℝ := ∑ j, q.2 j + u • E q
  have hout : Measurable out := by
    have := hE.meas
    unfold out; fun_prop
  have key (f : 𝕌 → (Fin r → ℝ) → ℝ) (hf : Measurable fun q : 𝕌 × (Fin r → ℝ) => f q.1 q.2) (h0 : ∀ s x, 0 ≤ f s x)
      (h2 : ∀ s x y, f s x ≤ 2 * f s y + 2 * ((x - y) ⬝ᵥ (x - y))) {b : ℝ} (hb : 0 < b) (hmb : min (ε / 4) (c / 4) ≤ b)
      (h3 : ∫⁻ q, ENNReal.ofReal (f q.1 (out q)) ∂(inputs (m + 1) S) ≤ ENNReal.ofReal b) :
      ∫⁻ x, ENNReal.ofReal (f x.1 (p.row u x)) ∂(datum ((m + 1) * w)) ≤ ENNReal.ofReal (2 * b + 2 * b) := by
    have hmf : Measurable fun q : Input r (m + 1) => f q.1 (out q) := hf.comp (measurable_fst.prodMk hout)
    refine bound_split (G := fun x => f x.1 (out (F.build x))) (H := fun x => (p.row u x - out (F.build x)) ⬝ᵥ (p.row u x - out (F.build x)))
      (hmf.comp F.measurable_build) (fun x => h0 _ _) (fun x => dot_nn _) (fun x => h2 _ _ _) hb.le hb.le ?_ (h1.trans (ENNReal.ofReal_le_ofReal hmb))
    have h4 := lintegral_map (μ := datum ((m + 1) * w)) hmf.ennreal_ofReal F.measurable_build
    rw [F.build_law hS] at h4
    exact (le_of_eq h4.symm).trans h3
  constructor
  · refine (key (lack Δ t) (lack_meas Δ t) (lack_nonneg Δ t) (lack_near Δ t) (show 0 < ε / 4 by positivity) (min_le_left _ _)
      (hE1.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _)))).trans (ENNReal.ofReal_le_ofReal (by linarith))
  · refine (key (fun _ => Band.beyond R) ((Band.measurable_beyond R).comp measurable_snd) (fun _ => Band.beyond_nonneg R) (fun _ => Band.beyond_le R)
      (show 0 < c / 4 by positivity) (min_le_right _ _) hE2).trans (ENNReal.ofReal_le_ofReal (by linarith))
end Multi
#print axioms Multi.sketch
