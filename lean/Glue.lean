import Label
import Pursuit.CostPass
/-! Tests that depend on the label, extended to every mark. -/
open MeasureTheory ProbabilityTheory Set Filter WithLp Matrix
open scoped Topology RealInnerProductSpace MatrixOrder ENNReal
set_option linter.unusedSectionVars false
noncomputable section
namespace Multi
open Projection.Law
variable {r : ℕ} {L M : ℝ} {h h' : Fin (r + 1) → Ev r → ℝ}

theorem tag_far {i j : Fin (r + 1)} (hij : i ≠ j) : 1 ≤ ‖tag i - tag j‖ := by
  have h1 := PiLp.norm_apply_le (tag i - tag j) i
  have h2 : (tag i - tag j : Ev (r + 1)) i = 1 := by simp [tag, hij]
  rw [h2] at h1; simpa using h1

/-- A family of tests as one test of the mark and the score. -/
def glue (M : ℝ) (h : Fin (r + 1) → Ev r → ℝ) (p : Joint (Ev (r + 1)) r) : ℝ :=
  max (-M) (Finset.univ.sup' Finset.univ_nonempty fun l => h l p.snd - 2 * M * ‖p.fst - tag l‖)

theorem glue_tag (hM : 0 ≤ M) (hh : ∀ l, Tame L M (h l)) (l : Fin (r + 1)) (z : Ev r) : glue M h (toLp 2 (tag l, z)) = h l z := by
  have h1 := abs_le.mp ((hh l).bdd z)
  refine le_antisymm (max_le h1.1 (Finset.sup'_le _ _ fun j _ => ?_)) (le_trans ?_ (le_max_right _ _))
  · by_cases hj : l = j
    · subst hj; simp
    · have h2 := abs_le.mp ((hh j).bdd z)
      have h3 := mul_le_mul_of_nonneg_left (tag_far hj) (by positivity : 0 ≤ 2 * M)
      show h j z - 2 * M * ‖tag l - tag j‖ ≤ h l z
      linarith
  · refine le_trans (le_of_eq ?_) (Finset.le_sup' (fun j => h j z - 2 * M * ‖tag l - tag j‖) (Finset.mem_univ l))
    simp

theorem glue_mono {z z' : Ev r} (hle : ∀ l, h l z ≤ h' l z' + L) (hL : 0 ≤ L) (θ : Ev (r + 1)) :
    glue M h (toLp 2 (θ, z)) ≤ glue M h' (toLp 2 (θ, z')) + L := by
  refine max_le ?_ (Finset.sup'_le _ _ fun j _ => ?_)
  · have := le_max_left (-M) (Finset.univ.sup' Finset.univ_nonempty fun l => h' l z' - 2 * M * ‖θ - tag l‖)
    exact this.trans (le_add_of_nonneg_right hL)
  · have h1 := (Finset.le_sup' (fun l => h' l z' - 2 * M * ‖θ - tag l‖) (Finset.mem_univ j)).trans (le_max_right (-M) _)
    have h2 := hle j
    refine le_trans ?_ (add_le_add h1 le_rfl)
    show h j z - 2 * M * ‖θ - tag j‖ ≤ h' j z' - 2 * M * ‖θ - tag j‖ + L
    linarith

theorem glue_BL (hL : 0 ≤ L) (hM : 0 ≤ M) (hh : ∀ l, Tame L M (h l)) : BL (L + 2 * M) M (glue M h) where
  lip x y := by
    have hd := WithLp.prod_dist_eq_of_L2 x y
    have h1 : ‖x.fst - y.fst‖ ≤ dist x y := by
      rw [hd, ← dist_eq_norm]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
    have h2 : ‖x.snd - y.snd‖ ≤ dist x y := by
      rw [hd, ← dist_eq_norm]; exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg _))
    refine max_le ((le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))) (Finset.sup'_le _ _ fun j _ => ?_)
    have h3 := (Finset.le_sup' (fun l => h l y.snd - 2 * M * ‖y.fst - tag l‖) (Finset.mem_univ j)).trans (le_max_right (-M) _)
    refine le_trans ?_ (add_le_add h3 le_rfl)
    have h4 := (hh j).lip x.snd y.snd
    have h5 : ‖y.fst - tag j‖ ≤ ‖x.fst - tag j‖ + ‖x.fst - y.fst‖ := by
      have := norm_sub_le (x.fst - tag j) (x.fst - y.fst); rwa [sub_sub_sub_cancel_left] at this
    have h6 := mul_le_mul_of_nonneg_left h2 hL
    have h7 := mul_le_mul_of_nonneg_left (h5.trans (add_le_add le_rfl h1)) (by positivity : 0 ≤ 2 * M)
    linarith
  bdd x := by
    refine abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (Finset.sup'_le _ _ fun j _ => ?_)⟩
    have h1 := (abs_le.mp ((hh j).bdd x.snd)).2
    have : 0 ≤ 2 * M * ‖x.fst - tag j‖ := by positivity
    linarith
end Multi
#print axioms Multi.glue_BL
