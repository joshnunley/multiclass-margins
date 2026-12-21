import Trial
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.LocallyConvex.Separation

/-! Joint feasibility at a finite grid, in the normed vector space
of tuples of symmetric matrices with the product PSD cone. -/
noncomputable section
namespace Multi
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

structure Region (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  errors : Set E
  slack : Set E
  inhabited : errors.Nonempty
  coin : Convex ℝ errors
  zero : (0 : E) ∈ slack
  add : ∀ x ∈ slack, ∀ y ∈ slack, x + y ∈ slack
  mul : ∀ x ∈ slack, ∀ q : ℝ, 0 ≤ q → q • x ∈ slack

namespace Region
variable (A : Region E)

def upper : Set E := {z | ∃ x ∈ A.errors, ∃ y ∈ A.slack, z=x+y}
def positive (f : E →L[ℝ] ℝ) := ∀ y ∈ A.slack, 0 ≤ f y

theorem mixture : Convex ℝ A.upper := by
  rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨x',hx',y',hy',rfl⟩ a b ha hb hab
  refine ⟨_,A.coin hx hx' ha hb hab,_,A.add _ (A.mul _ hy _ ha) _ (A.mul _ hy' _ hb),?_⟩
  rw [smul_add,smul_add,add_add_add_comm]

theorem dual {f : E →L[ℝ] ℝ} {u : ℝ}
    (sep : ∀ z ∈ closure A.upper, u < f z) : A.positive f := by
  intro y hy
  obtain ⟨x,hx⟩ := A.inhabited
  have aux (a : ℝ) (ha : 0 ≤ a) : u < f x + a*f y := by
    have h := sep _ (subset_closure (s:=A.upper)
      (show x + a • y ∈ A.upper from ⟨x,hx,_,A.mul _ hy _ ha,rfl⟩))
    simpa using h
  by_contra! h
  have hu := aux 0 le_rfl
  have hn : 0 < -f y := neg_pos.mpr h
  have hv : 0 ≤ f x-u := by linarith
  have hs := aux _ (div_nonneg hv hn.le)
  have eq := div_mul_cancel₀ (f x-u) hn.ne'
  linarith

theorem joint {B : E}
    (tests : ∀ f : E →L[ℝ] ℝ, A.positive f → ∀ ε > 0, ∃ x ∈ A.errors, f x < f B+ε) :
    B ∈ closure A.upper := by
  by_contra bad
  obtain ⟨f,u,h,sep⟩ :=
    geometric_hahn_banach_point_closed A.mixture.closure isClosed_closure bad
  obtain ⟨x,hx,hf⟩ := tests f (A.dual sep) _ (sub_pos.mpr h)
  have ha : x ∈ A.upper := ⟨x,hx,0,A.zero,(add_zero _).symm⟩
  linarith [sep _ (subset_closure ha)]

theorem simultaneous {B : E}
    (tests : ∀ f : E →L[ℝ] ℝ, A.positive f → ∀ ε > 0, ∃ x ∈ A.errors, f x < f B+ε)
    (ε : ℝ) (he : 0 < ε) :
    ∃ x ∈ A.errors, ∃ y ∈ A.slack, ‖B-(x+y)‖ < ε := by
  obtain ⟨_,⟨x,hx,y,hy,rfl⟩,hd⟩ := Metric.mem_closure_iff.mp (A.joint tests) ε he
  exact ⟨x,hx,y,hy,by rwa [← dist_eq_norm]⟩

end Region
end Multi

#print axioms Multi.Region.mixture
#print axioms Multi.Region.dual
#print axioms Multi.Region.joint
#print axioms Multi.Region.simultaneous
