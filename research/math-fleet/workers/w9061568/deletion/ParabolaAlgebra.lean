prelude
import Init.Grind.Ring
import Init.Grind.Tactics
import Init.Grind.Lemmas

namespace FourPointLines

variable {K : Type} [Lean.Grind.CommRing K]

/-- Two distinct intersections with one vertically translated parabola
determine the slope of a nonvertical line over any integral domain. -/
theorem parabola_chord_slope
    (noZeroProduct : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0)
    {u v slope intercept shift : K} (ne : u ≠ v)
    (upperU : u*u + shift = slope*u + intercept)
    (upperV : v*v + shift = slope*v + intercept) :
    slope = u + v := by
  have factor : (u-v)*(u+v-slope) = 0 := by grind
  rcases noZeroProduct _ _ factor with h | h
  · exfalso
    apply ne
    grind
  · grind

/-- The abscissae u,v of the two upper intersections and x of a lower
intersection satisfy the nondegenerate incidence equation used in the count. -/
theorem two_parabola_incidence
    (noZeroProduct : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0)
    {x u v slope intercept shift : K} (ne : u ≠ v)
    (upperU : u*u + shift = slope*u + intercept)
    (upperV : v*v + shift = slope*v + intercept)
    (lowerX : x*x = slope*x + intercept) :
    (x-u)*(x-v) = shift := by
  have hs := parabola_chord_slope noZeroProduct ne upperU upperV
  subst slope
  grind

/-- A chord meets a quadratic graph only at its two known abscissae. -/
theorem parabola_at_most_two
    (noZeroProduct : ∀ a b : K, a * b = 0 → a = 0 ∨ b = 0)
    {x u v slope intercept shift : K} (ne : u ≠ v)
    (upperU : u*u + shift = slope*u + intercept)
    (upperV : v*v + shift = slope*v + intercept)
    (upperX : x*x + shift = slope*x + intercept) :
    x = u ∨ x = v := by
  by_cases eq : x = u
  · exact Or.inl eq
  · have h := parabola_chord_slope noZeroProduct ne upperU upperV
    have h' := parabola_chord_slope noZeroProduct (Ne.symm eq) upperU upperX
    exact Or.inr (by grind)

/-- The chord-incidence surface includes every triple solving its equation. -/
theorem parabola_incidence_converse
    {x u v shift : K} (h : (x-u)*(x-v) = shift) :
    let slope := u+v
    let intercept := shift-u*v
    u*u+shift = slope*u+intercept ∧ v*v+shift = slope*v+intercept ∧
      x*x = slope*x+intercept := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩ <;> grind

#print axioms parabola_at_most_two
#print axioms parabola_incidence_converse
#print axioms parabola_chord_slope
#print axioms two_parabola_incidence
end FourPointLines
