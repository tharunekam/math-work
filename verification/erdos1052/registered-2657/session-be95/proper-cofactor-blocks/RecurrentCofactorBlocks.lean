module
prelude
public import BoundedRepeatedPrime
public import IntervalForms
public import BinaryHalfParity

@[expose] public section
namespace UniformBinary

/-- The waiting time for the next full excluded block is bounded independently
of its starting threshold. One bound works for all multipliers and all allowed
repeated primes z≤Z simultaneously. -/
theorem bounded_wait_cofactor_blocks (Z length : Nat) :
    ∃ W : Nat, ∀ B : Nat, ∃ j : Nat, B<j ∧ j≤B+W ∧
      ∀ i : Nat, i<length → ∀ H n z : Nat, z≤Z → 3≠z →
      Erdos1052.IsUnitaryPerfect n →
      (∀ p : Nat, Nat.Prime p ∧ p≠2 ∧ p^2∣n ↔ p=z) →
      padicValNat 2 n % 4 = 2 → padicValNat 2 n ≠ 2*(H*(j+i)) := by
  obtain ⟨R,C,pos,hit⟩ := simultaneous_bounded_repeated_prime Z (blockForms length)
  refine ⟨R+C,?_⟩
  intro B
  obtain ⟨u,above,near⟩ := next_index R C B pos
  refine ⟨R+C*u,above,near,?_⟩
  intro i hi H n z small three hu unique four eqn
  have dvd : (position i).offset+(position i).slope*(R+C*u) ∣ H*(R+C*u+i) := by
    change i+1*(R+C*u) ∣ H*(R+C*u+i)
    rw [Nat.one_mul,Nat.add_comm i]
    exact Nat.dvd_mul_left _ _
  exact hit u (position i) (position_mem hi) _ dvd (odd_of_double four eqn)
    n z small three hu unique eqn
end UniformBinary

#print axioms UniformBinary.bounded_wait_cofactor_blocks
