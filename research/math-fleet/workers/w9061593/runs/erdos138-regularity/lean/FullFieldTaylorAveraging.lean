import CubicInverseCore

namespace E138Regularity.Higher

open scoped BigOperators

/-- Center the physical bilinear character at the actual corner of a box
whose three coordinate increments share q. -/
theorem physical_bilinear_taylor {K : Type*} [CommRing K] (A B C D x y i j q : K) :
    q * (A * (x + i*q) * (y + j*q) + B*(x+i*q) + C*(y+j*q)+D) =
      q*(A*x*y+B*x+C*y+D) + i*(q^2*(A*y+B)) + j*(q^2*(A*x+C)) +
        i*j*(q^3*A) := by ring

/-- Shifting the base point in the first derivative mixes only the higher
Taylor coordinate, with exactly one factor of the index displacement. -/
theorem graded_first_taylor_rebase {K : Type*} [CommRing K] (A B y j q : K) :
    q^2 * (A*(y-j*q)+B) = q^2*(A*y+B) - j*(q^3*A) := by ring

/-- Uniform averaging over all cyclic centers counts each marked box
incidence equally after recentering at its marked physical point. -/
theorem marked_box_origin_swap {G Q I : Type*} [AddCommGroup G]
    [Fintype G] [Fintype Q] [Fintype I] (weight : G → Q → ℝ) (marks : G → ℝ)
    (shift : I → Q → G) :
    (𝔼 q : Q, 𝔼 i : I, 𝔼 o : G, weight o q * marks (o + shift i q)) =
      𝔼 q : Q, 𝔼 i : I, 𝔼 v : G, weight (v - shift i q) q * marks v := by
  apply Finset.expect_congr rfl
  intro q _
  apply Finset.expect_congr rfl
  intro i _
  exact Fintype.expect_equiv (Equiv.addRight (shift i q)) _ _ (fun o => by simp)

/-- The one-step differencing identity used by the complete finite-field
cubic Weyl estimate, with no incomplete sum or integer search interval. -/
theorem cyclic_cubic_differencing {K : Type*} [CommRing K] (A B C D x t : K) :
    (A*(x+t)^3+B*(x+t)^2+C*(x+t)+D) - (A*x^3+B*x^2+C*x+D) =
      (3*A*t)*x^2 + (3*A*t^2+2*B*t)*x + (A*t^3+B*t^2+C*t) := by ring

end E138Regularity.Higher
