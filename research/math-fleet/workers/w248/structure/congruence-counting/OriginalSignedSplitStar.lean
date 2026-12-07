prelude
import Init.Omega
import Init.Data.Nat.MinMax

namespace MO515077.SignedSplitStar

/-- The two signed translation heights away from cyclic wrap. The parameter m is
the shortest mixed spelling, which can realize either central sign. -/
def positive (k m : Nat) : Nat := min k m
def negative (k m : Nat) : Nat := min (k+2) m

theorem split_center {k m D : Nat}
    (terminal : negative k m = D) (split : positive k m < D) :
    positive k m = k ∧ k < D ∧ D ≤ k+2 ∧ D ≤ m := by
  simp only [positive, negative] at *
  omega

/-- Extending a mixed spelling of the outward shear by one inverse shear
gives a mixed spelling at the split. Both outward signs lie in the last
two layers, with exact positive height at a two-layer split. -/
theorem outward {k m mOut D : Nat}
    (terminal : negative k m = D) (split : positive k m < D)
    (step : m ≤ mOut + 1) :
    D ≤ positive (k+1) mOut + 1 ∧ D ≤ negative (k+1) mOut + 1 ∧
    (D = k+2 → positive (k+1) mOut = D-1) := by
  have hs := split_center terminal split
  simp only [positive, negative] at *
  omega

/-- The inward positive shear lies strictly below the last two layers. Its
negative mate is one step from the terminal split. -/
theorem inward {i m mIn D : Nat}
    (terminal : negative (i+1) m = D) (split : positive (i+1) m < D)
    (step : m ≤ mIn + 1) :
    positive i mIn = i ∧ positive i mIn + 1 < D ∧ D ≤ negative i mIn + 1 := by
  have hs := split_center terminal split
  simp only [positive, negative] at *
  omega

#print axioms split_center
#print axioms outward
#print axioms inward
end MO515077.SignedSplitStar
