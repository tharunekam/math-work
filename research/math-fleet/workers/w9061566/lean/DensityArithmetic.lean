module
public import Init

@[expose] public section

namespace Erdos28.Frequencies

/-- With mass at 0, 2 and 4, the moment identity isolates the exact improvement
over 7/32. The weights may be integers after clearing a common denominator. -/
theorem capFiveIdentity (a b c : Int) :
    let N := a+b+c
    let S := 2*b+4*c
    let Q := 4*b+16*c
    32*N*a-7*N*N=(2*S-5*N)*(2*S-5*N)+4*(N*Q-S*S-N*S) := by
  dsimp
  grind

/-- A lower bound for the unnormalized excess variance gives an explicit
lower bound for the mass at zero. -/
theorem capFiveExcess (a b c D : Int)
    (dispersion : D ≤ (a+b+c)*(4*b+16*c)-(2*b+4*c)*(2*b+4*c)-(a+b+c)*(2*b+4*c)) :
    7*(a+b+c)*(a+b+c)+4*D ≤ 32*(a+b+c)*a := by
  have sq (x : Int) : 0 ≤ x*x := by
    by_cases hx : 0 ≤ x
    · exact Int.mul_nonneg hx hx
    · have hn : 0 ≤ -x := by omega
      have h := Int.mul_nonneg hn hn
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg] at h
      exact h
  have h := capFiveIdentity a b c
  dsimp at h
  have nn := sq (2*(2*b+4*c)-5*(a+b+c))
  omega

/-- Exact comparison in the final density constant, after clearing
the positive denominators. -/
theorem comparison : (2000000000000 : Nat) < 23837*100000000 := by decide

#print axioms capFiveIdentity
#print axioms capFiveExcess
#print axioms comparison
end Erdos28.Frequencies
