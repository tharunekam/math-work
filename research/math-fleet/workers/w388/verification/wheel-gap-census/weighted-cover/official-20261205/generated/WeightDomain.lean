prelude
import Init.Omega
import Init.Data.List.Lemmas
namespace WheelWeighted73

def oddPrimes : List Nat := [3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73]

def Covered (a : Nat → Nat) : Prop :=
  ∀ i, 1 ≤ i → i ≤ 95 → ∃ p ∈ oddPrimes, i%p=a p%p

end WheelWeighted73
