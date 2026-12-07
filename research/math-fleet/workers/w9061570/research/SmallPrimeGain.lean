prelude
import Init.Data.Nat.Lemmas
import Init.Data.List.Basic

set_option maxRecDepth 20000

namespace OeisA67599Research

/-- Product and decimal code for a selected subset of the small prime blocks.
The supplied prime lists contain only primes below 100. -/
def smallPrimeEncoding (exponent : Nat) : List Nat → Nat → Nat × Nat → Nat × Nat
  | [], _, state => state
  | p :: ps, mask, state =>
      let next := if mask % 2 = 1 then
        (state.1 * p^exponent,
         state.2 * (if p < 10 then 100 else 1000) + 10*p + exponent)
        else state
      smallPrimeEncoding exponent ps (mask / 2) next

/-- Exact maximum over all square-exponent small-prime supports containing two. -/
theorem even_small_prime_gain :
    ∀ mask : Fin 1024,
      let state := smallPrimeEncoding 2 [3,5,7,11,13,17,19,23,29,31] mask.val (4,22)
      (state.2+1)*40224510201185827416900 ≤
        22325272112132172192232292313*state.1 := by
  decide +kernel

/-- The exact finite bound when the prime five is excluded. -/
theorem even_no_five_small_prime_gain :
    ∀ mask : Fin 512,
      let state := smallPrimeEncoding 2 [3,7,11,13,17,19,23,29,31] mask.val (4,22)
      (state.2+1)*1608980408047433096676 ≤
        223272112132172192232292313*state.1 := by
  decide +kernel

/-- Odd supports coprime to five include the empty-support case. -/
theorem odd_no_five_small_prime_gain :
    ∀ mask : Fin 512,
      let state := smallPrimeEncoding 2 [3,7,11,13,17,19,23,29,31] mask.val (1,0)
      (state.2+1)*402245102011858274169 ≤
        3272112132172192232292313*state.1 := by
  decide +kernel

/-- Only two and three have a positive cube-exponent contribution. -/
theorem cube_small_prime_gain :
    ∀ mask : Fin 4,
      let state := smallPrimeEncoding 3 [2,3] mask.val (1,0)
      36*(state.2+1) ≤ 389*state.1 := by
  decide +kernel

end OeisA67599Research
