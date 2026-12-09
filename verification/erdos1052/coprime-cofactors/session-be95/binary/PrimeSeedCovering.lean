module
prelude
public import GeneralSeedCovering
public import CofactorProgression

@[expose] public section

namespace Uniform53

/-- At every dyadic level, every natural arithmetic progression of positive step has
arbitrarily late blocks in which every term has a large odd seed divisor. Each
divisor d has a companion prime 2^(k+1)d+1 congruent to 2 modulo 53 and to 8 modulo 9. -/
theorem arbitrary_prime_seed_blocks (k a s length B D : Nat) (hs : 0<s) :
    ∃ j, B<j ∧ ∀ i : Nat, i<length → ∃ d q : Nat,
      D<d ∧ (∃ t : Nat, d=2*t+1) ∧ Nat.Prime q ∧ q=2^(k+1)*d+1 ∧
      q%53=2 ∧ 9∣q+1 ∧ d∣a+s*(j+i) :=
  CofactorCovering.prime_seed_blocks Uniform53.exists_seed_progression k a s length B D hs

end Uniform53
