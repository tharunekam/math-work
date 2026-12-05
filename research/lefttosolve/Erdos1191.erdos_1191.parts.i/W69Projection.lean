import Mathlib

/-! # Recovering two triples from their six unordered coordinate projections -/

namespace W69Projection

/-- The two pairs agree with multiplicity, up to exchanging their entries. -/
def PairMatches (a b c d : ℕ) : Prop :=
  (a = c ∧ b = d) ∨ (a = d ∧ b = c)

set_option maxHeartbeats 1600000 in
/-- The six successive place exponents in the cubic growth construction
determine the two parameter triples, up to a single common exchange. -/
theorem recover {a b c d e f x y z u v w : ℕ}
    (h1 : PairMatches a d x u)
    (h2 : PairMatches (a+b) (d+e) (x+y) (u+v))
    (h3 : PairMatches (a+2*b) (d+2*e) (x+2*y) (u+2*v))
    (h4 : PairMatches (a+2*b+c) (d+2*e+f) (x+2*y+z) (u+2*v+w))
    (h5 : PairMatches (a+2*b+2*c) (d+2*e+2*f) (x+2*y+2*z) (u+2*v+2*w))
    (h6 : PairMatches (2*a+2*b+2*c) (2*d+2*e+2*f)
          (2*x+2*y+2*z) (2*u+2*v+2*w)) :
    (a = x ∧ b = y ∧ c = z ∧ d = u ∧ e = v ∧ f = w) ∨
    (a = u ∧ b = v ∧ c = w ∧ d = x ∧ e = y ∧ f = z) := by
  rcases h1 with ⟨h1, g1⟩ | ⟨h1, g1⟩ <;>
    rcases h2 with ⟨h2, g2⟩ | ⟨h2, g2⟩ <;>
    rcases h3 with ⟨h3, g3⟩ | ⟨h3, g3⟩ <;>
    rcases h4 with ⟨h4, g4⟩ | ⟨h4, g4⟩ <;>
    rcases h5 with ⟨h5, g5⟩ | ⟨h5, g5⟩ <;>
    rcases h6 with ⟨h6, g6⟩ | ⟨h6, g6⟩
  all_goals first
    | left; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩
    | right; exact ⟨by omega, by omega, by omega, by omega, by omega, by omega⟩

end W69Projection
