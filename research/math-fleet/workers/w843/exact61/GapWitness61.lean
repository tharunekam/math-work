prelude
import IntegerWitness61
import Init.Data.Nat.Gcd

namespace Fleet687.Exact61

/-- The least nonnegative CRT solution for the explicit translated covering assignment. -/
def firstUnit : Nat := 102569189200186718459719

def period : Nat := 117288381359406970983270

theorem period_eq_prime_product : period = listedPrimes.prod := by decide +kernel

theorem translated_residues :
    ∀ p ∈ listedPrimes, (firstUnit + residue p) % p = 0 := by decide +kernel

/-- Two consecutive reduced residues modulo the 61-primorial at distance 132. -/
theorem consecutive_units :
    Nat.gcd firstUnit period = 1 ∧ Nat.gcd (firstUnit + 132) period = 1 ∧
    ∀ n : Nat, firstUnit < n → n < firstUnit + 132 → 1 < Nat.gcd n period := by
  have interior : ∀ i ∈ List.range 131, 1 < Nat.gcd (firstUnit + (i+1)) period := by
    decide +kernel
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  intro n lower upper
  let i := n - firstUnit - 1
  have hi : i < 131 := by dsimp [i]; omega
  have eq : firstUnit + (i+1) = n := by dsimp [i]; omega
  simpa only [eq] using interior i (List.mem_range.mpr hi)

#print axioms translated_residues
#print axioms period_eq_prime_product
#print axioms consecutive_units

end Fleet687.Exact61
