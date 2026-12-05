module
prelude
public import Init.Omega
public import Init.ByCases
import Init.RCases

@[expose] public section
namespace FibonacciCover.MixedElevenThirteen

/--
On the 143 by 143 grid, the exclusive 11-primes repeat each hit 169 times,
the exclusive 13-primes repeat each hit 121 times, and each shared prime
has at most 286 hits. At top exponent one, exact spectra give one of the
two cap pairs according to the parity of the first Fibonacci index.
-/
theorem unit_valuation_union_budget
    (x y z a b : Nat)
    (eleven : 18 ≤ x + z) (thirteen : 25 ≤ y + z)
    (total : x + y + z ≤ 29)
    (caps : (a ≤ 8*x + 4 ∧ b ≤ 6*y + 18) ∨
            (a ≤ 8*x ∧ b ≤ 6*y + 19)) :
    169*a + 121*b + 286*z ≤ 20252 := by
  cases caps with
  | inl h => obtain ⟨hx, hy⟩ := h; omega
  | inr h => obtain ⟨hx, hy⟩ := h; omega

/-- The higher 11-valuation case uses the completely uniform single-prime
bounds 12 and 10 together with the requirement of 28 top 11-primes. -/
theorem higher_eleven_union_budget
    (x y z a b : Nat)
    (eleven : 28 ≤ x + z) (thirteen : 25 ≤ y + z)
    (total : x + y + z ≤ 29) (ca : a ≤ 12*x) (cb : b ≤ 10*y) :
    169*a + 121*b + 286*z ≤ 16186 := by omega

/-- Arithmetic conclusion for a fully covered grid, including both higher
valuation alternatives. The geometric and enumeration inputs are explicit. -/
theorem thirty_of_eleven_and_thirteen
    (x y z a b : Nat)
    (eleven : 18 ≤ x + z) (thirteen : 25 ≤ y + z)
    (caps :
      ((a ≤ 8*x + 4 ∧ b ≤ 6*y + 18) ∨ (a ≤ 8*x ∧ b ≤ 6*y + 19)) ∨
      (28 ≤ x + z ∧ a ≤ 12*x ∧ b ≤ 10*y) ∨
      37 ≤ y + z)
    (covers : 20449 ≤ 169*a + 121*b + 286*z) :
    30 ≤ x + y + z := by
  by_cases enough : 30 ≤ x + y + z
  · exact enough
  · have small : x + y + z ≤ 29 := by omega
    cases caps with
    | inl base =>
      have limit := unit_valuation_union_budget x y z a b eleven thirteen small base
      omega
    | inr higher =>
      cases higher with
      | inl h =>
        obtain ⟨more, ca, cb⟩ := h
        have limit := higher_eleven_union_budget x y z a b more thirteen small ca cb
        omega
      | inr many => omega

#print axioms unit_valuation_union_budget
#print axioms higher_eleven_union_budget
#print axioms thirty_of_eleven_and_thirteen
end FibonacciCover.MixedElevenThirteen
