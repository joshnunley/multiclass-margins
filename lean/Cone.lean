import Trial
import Mathlib.Tactic.Module

/-! Use the space of displacements equipped with the normalized prediction
norm. The cone consists of terminal scores satisfying all weak comparisons
almost surely. The vector v is the label-dependent unit margin offset. -/
noncomputable section
namespace Multi

structure Cone (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  Z : E
  v : E
  C : Set E
  zero : 0 ∈ C
  shift : v ∈ C
  add : ∀ x ∈ C, ∀ y ∈ C, x+y ∈ C
  scale : ∀ x ∈ C, ∀ q : ℝ, 0 ≤ q → q • x ∈ C
  cheap : ‖v‖ ≤ 1

namespace Cone
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (A : Cone E)

def fits (t : ℝ) (D : E) := A.Z + D - t • A.v ∈ A.C

theorem shift_fit {x y : ℝ} {D : E} (h : A.fits x D) :
    A.fits y (D + (y-x) • A.v) := by
  unfold fits
  rw [show A.Z+(D+(y-x) • A.v)-y • A.v=A.Z+D-x • A.v by module]
  exact h

theorem blend {x y q : ℝ} {D F : E} (h : A.fits x D) (g : A.fits y F)
    (hq : 0 ≤ q) (hq' : q ≤ 1) :
    A.fits ((1-q)*x+q*y) ((1-q) • D+q • F) := by
  unfold fits
  rw [show A.Z+((1-q) • D+q • F)-((1-q)*x+q*y) • A.v =
      (1-q) • (A.Z+D-x • A.v)+q • (A.Z+F-y • A.v) by module]
  exact A.add _ (A.scale _ h _ (sub_nonneg.mpr hq')) _ (A.scale _ g _ hq)

def trial : Trial where
  costs t := {a | ∃ D, A.fits t D ∧ ‖D‖ = a}
  feasible t := ⟨_,t • A.v-A.Z, by simpa [fits] using A.zero, rfl⟩
  nonneg := by rintro _ _ ⟨D,_,rfl⟩; exact norm_nonneg D
  weaken := by
    rintro x y h _ ⟨D,hD,rfl⟩
    refine ⟨D,?_,rfl⟩
    unfold fits
    rw [show A.Z+D-x • A.v=(A.Z+D-y • A.v)+(y-x) • A.v by module]
    exact A.add _ hD _ (A.scale _ A.shift _ (sub_nonneg.mpr h))
  move := by
    rintro x y h _ ⟨D,hD,rfl⟩
    refine ⟨_,⟨_,A.shift_fit (y:=y) hD,rfl⟩, (norm_add_le _ _).trans ?_⟩
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith [A.cheap]
  blend := by
    rintro x y q hq hq' _ ⟨D,hD,rfl⟩ _ ⟨F,hF,rfl⟩
    refine ⟨_,⟨_,A.blend hD hF hq hq',rfl⟩, (norm_add_le _ _).trans ?_⟩
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hq'),abs_of_nonneg hq]

theorem test_lower {b t : ℝ} (h : ∀ D, A.fits t D → b ≤ ‖D‖^2) :
    b ≤ (A.trial.price t)^2 := by
  have aux : Real.sqrt b ≤ A.trial.price t := by
    apply Trial.lower
    rintro _ ⟨D,hD,rfl⟩
    exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _,h D hD⟩
  exact (Real.sqrt_le_iff.mp aux).2

end Cone
end Multi
#print axioms Multi.Cone.shift_fit
#print axioms Multi.Cone.blend
#print axioms Multi.Cone.test_lower
