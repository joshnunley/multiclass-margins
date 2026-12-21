import Transfer
/-! The small-set tolerance is selected before the initial error
tolerance. Two distinct truncations remove any dependence cycle. -/
noncomputable section
namespace Multi.Transport

theorem scaled {b K : ℝ} (hb : 0 < b) (hk : 0 < K) :
    ∃ y > 0, ∀ x : ℝ, 0 ≤ x → x ≤ y → K*x^2 ≤ b := by
  refine ⟨Real.sqrt (b/K),Real.sqrt_pos_of_pos (div_pos hb hk),?_⟩
  intro x hx he
  exact (le_div_iff₀' hk).mp ((Real.le_sqrt hx (div_pos hb hk).le).mp he)

theorem calibrate {c₀ : ℝ} (hc : 0 < c₀) (b : ℝ) (tail : ℝ → ℝ)
    (uniform : ∀ x > 0, ∃ N, tail N ≤ x) :
    ∃ η > 0, ∃ N, ∀ e > 0, ∃ M, ∃ ξ > 0, ∀ z, 0 ≤ z → z ≤ ξ →
      factor M b*z^2+4*tail M ≤ e^2 ∧
      3*(1+factor N b)*z^2+15*tail N+3*N^2*η ≤ c₀^2 := by
  obtain ⟨N,hN⟩ := uniform (c₀^2/45) (by positivity)
  let η := c₀^2/(9*(N^2+1))
  have hη : 0 < η := by unfold η; positivity
  have hb : 9*N^2*η ≤ c₀^2 := by
    have he : 9*(N^2+1)*η=c₀^2 := by unfold η; field_simp
    linarith
  refine ⟨η,hη,N,?_⟩
  intro e he
  obtain ⟨M,hM⟩ := uniform (e^2/8) (by positivity)
  obtain ⟨x,hx,hx'⟩ := scaled (K:=factor M b) (b:=e^2/2)
    (by positivity) (by unfold factor; positivity)
  obtain ⟨y,hy,hy'⟩ := scaled (K:=3*(1+factor N b)) (b:=c₀^2/3)
    (by positivity) (by unfold factor; positivity)
  refine ⟨M,min x y,lt_min hx hy,?_⟩
  intro z hz hz'
  obtain ⟨h1,h2⟩ := le_min_iff.mp hz'
  constructor
  · linarith [hx' z hz h1]
  · linarith [hy' z hz h2]

end Multi.Transport
#print axioms Multi.Transport.scaled
#print axioms Multi.Transport.calibrate
