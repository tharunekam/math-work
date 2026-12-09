module
prelude
public import BoundedRepeatedPrime
public import PrimeSeedCovering
public import BinaryHalfParity

@[expose] public section
namespace UniformBinary

/-- On every positive-step progression, arbitrarily late blocks of any finite
length are excluded as cofactors of the binary exponent. The same block works
for every multiplier H and every bounded candidate for the repeated odd prime. -/
theorem excluded_cofactor_blocks (Z a s length B : Nat) (step : 0<s) :
    ∃ j : Nat, B<j ∧ ∀ i : Nat, i<length → ∀ H n z : Nat, z≤Z → 3≠z →
      Erdos1052.IsUnitaryPerfect n →
      (∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=z) →
      padicValNat 2 n % 4 = 2 →
      padicValNat 2 n ≠ 2*(H*(a+s*(j+i))) := by
  obtain ⟨j,big,all⟩ := Uniform53.arbitrary_prime_seed_blocks 1 a s length B Z step
  refine ⟨j,big,?_⟩
  intro i inside H n z small three hu unique four eqn
  obtain ⟨d,q,large,od,prime,shape,_,nine,div⟩ := all i inside
  have shape4 : q=4*d+1 := shape
  exact Registered2657Binary.forbidden_from_binary_seed prime
    (CanonicalUniformArithmetic.q_two nine) (q_ne_of_large shape4 large small) three nine
    (BinaryCofactor53.quadratic_character_binary_seed prime shape4 od)
    (odd_of_double four eqn) hu unique eqn (Nat.dvd_mul_left_of_dvd div H)

/-- The proper 2657-cofactor problem admits arbitrary simultaneous gaps for the
entire four-prime family, with its finite set enlarged to every z≤97 except 3. -/
theorem registered_2657_cofactor_gaps (length B : Nat) :
    ∃ j : Nat, B<j ∧ ∀ i : Nat, i<length → ∀ n z : Nat, z≤97 → 3≠z →
      Erdos1052.IsUnitaryPerfect n →
      (∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=z) →
      padicValNat 2 n % 4 = 2 →
      padicValNat 2 n ≠ 2*(2657*(j+i)) := by
  obtain ⟨j,large,hit⟩ := excluded_cofactor_blocks 97 0 1 length B (by decide)
  refine ⟨j,large,?_⟩
  intro i hi
  simpa only [Nat.one_mul,Nat.zero_add] using hit i hi 2657
end UniformBinary
