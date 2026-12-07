import Init.Omega

namespace UniformEighteenFrontier

theorem ordinary_lower (E A H : Int) (signed : E-H ≤ 452)
    (fork : 6*A-378 ≤ 816-E-H) (large : 1081 ≤ 2*E+A) : 484 ≤ E := by omega

theorem tight_484 (A H : Int) (signed : 484-H ≤ 452)
    (fork : 6*A-378 ≤ 816-484-H) (large : 1081 ≤ 2*484+A) :
    A=113 ∧ H=32 := by omega

theorem upper_from_frontier (E A H : Int) (signed : E-H ≤ 452)
    (fork : 6*A-378 ≤ 816-E-H) (ordinary : E ≤ 486)
    (e486 : E=486 → A≤108) (e485 : E=485 → A≤108)
    (last : E=484 → A=113 → H=32 → False) : 2*E+A ≤ 1080 := by
  by_cases bound : 2*E+A ≤ 1080
  · exact bound
  exfalso
  have high : 1081 ≤ 2*E+A := by omega
  have low := ordinary_lower E A H signed fork high
  by_cases x : E=484
  · subst E
    obtain ⟨a,b⟩ := tight_484 A H signed fork high
    exact last rfl a b
  · by_cases y : E=485
    · have := e485 y
      omega
    · have : E=486 := by omega
      have := e486 this
      omega

theorem sharp_score : 2*(486 : Int)+108=1080 := by decide

theorem uniform_density_cross_multiplied : 9*(3*(1080 : Nat))=5*(18^3) := by decide

end UniformEighteenFrontier
