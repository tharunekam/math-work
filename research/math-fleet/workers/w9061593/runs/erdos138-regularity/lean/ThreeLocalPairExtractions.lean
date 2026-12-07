import CubicInverseCore

namespace E138Regularity.Higher

theorem fit_marked_residue_window (M L a b : ℕ) (room : L ≤ M)
    (inside : b < M) (span : b < a+L) :
    ∃ s : ℕ, s ≤ a ∧ b < s+L ∧ s+L ≤ M := by
  by_cases h : a ≤ M-L
  · exact ⟨a, le_rfl, span, by omega⟩
  · exact ⟨M-L, by omega, by omega, by omega⟩

theorem heavy_projection_retains_mass {I : Type*} (T : Finset I)
    (weight : I → ℝ) (threshold : ℝ) (heavy : ∀ i ∈ T, threshold ≤ weight i) :
    (T.card : ℝ) * threshold ≤ ∑ i ∈ T, weight i := by
  calc
    (T.card : ℝ) * threshold = ∑ _i ∈ T, threshold := by simp
    _ ≤ ∑ i ∈ T, weight i := Finset.sum_le_sum heavy

def plane_eval {K : Type*} [CommRing K] (a : Fin 4 → K) (x y : K) : K :=
  a 0 + a 1*x + a 2*y + a 3*x*y

theorem assemble_three_residual_planes {K : Type*} [Field K]
    (A B C D : Fin 4 → K) (z₁ z₂ : K) :
    ∃ a b c d e f g h : K, ∀ x y z : K,
      plane_eval A x z + plane_eval B y z +
      ((z₂-z)*plane_eval C x y + (z-z₁)*plane_eval D x y)/(z₂-z₁) =
      a+b*x+c*y+d*x*y+z*(e+f*x+g*y+h*x*y) := by
  refine ⟨A 0+B 0+(z₂*C 0-z₁*D 0)/(z₂-z₁),
    A 1+(z₂*C 1-z₁*D 1)/(z₂-z₁),
    B 1+(z₂*C 2-z₁*D 2)/(z₂-z₁), (z₂*C 3-z₁*D 3)/(z₂-z₁),
    A 2+B 2+(D 0-C 0)/(z₂-z₁), A 3+(D 1-C 1)/(z₂-z₁),
    B 3+(D 2-C 2)/(z₂-z₁), (D 3-C 3)/(z₂-z₁), ?_⟩
  intro x y z
  unfold plane_eval
  ring

end E138Regularity.Higher
