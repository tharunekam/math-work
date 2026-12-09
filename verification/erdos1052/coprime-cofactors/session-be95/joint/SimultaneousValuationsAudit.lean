module
prelude
public import SimultaneousValuations
public import BoundedRepeatedPrime
#print axioms UniformBinary.simultaneous_bounded_repeated_prime
#print axioms Uniform53.simultaneous_two_and_fifty_three

example (forms : List CofactorAffine.Form) :
    ∃ R C : Nat, 0<C ∧ ∀ i f, f∈forms →
      let z := f.offset+f.slope*(R+C*i)
      @Odd Nat Nat.instSemiring z → ∀ n : Nat, Erdos1052.IsUnitaryPerfect n →
        (∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=53) →
        (padicValNat 2 n ≠ 2*z ∧
            (@DFunLike.coe (@Finsupp Nat Nat (@MulZeroClass.toZero Nat Nat.instMulZeroClass))
              Nat (fun _ => Nat) (@Finsupp.instFunLike Nat Nat
                (@MulZeroClass.toZero Nat Nat.instMulZeroClass)) (Nat.factorization n) 53) ≠ 2*z) :=
  Uniform53.simultaneous_two_and_fifty_three forms
