module
prelude
public import BinaryCofactorArithmetic
public import CofactorDirichlet

@[expose] public section
namespace BinaryPrimeSeed

/-- Arbitrarily large binary cofactors coprime to any positive modulus arise from primes 4d+1
with 9 dividing the successor of the prime. -/
theorem fresh {M B : Nat} (pos : 0 < M) :
    ∃ d q : Nat, B < d ∧ d%2=1 ∧ d.Coprime M ∧ Nat.Prime q ∧
      q=4*d+1 ∧ q≠53 ∧ 9∣q+1 :=
  ElementaryBinaryParameters.arbitrarily_large CofactorDirichlet.prime_gt M B pos

end BinaryPrimeSeed
