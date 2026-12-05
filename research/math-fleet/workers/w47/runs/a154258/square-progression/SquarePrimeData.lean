module
prelude
public import BitFactors
public import SquarePrimeMask
import Init.ByCases
@[expose] public section
namespace A154258.SquareProgression



set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem factor_table : (List.range 128).all (Bits.factorTest primes 16381) = true := by decide +kernel
theorem marks_small {p : Nat} (h : primes.testBit p = true) : 2 ≤ p ∧ p ≤ 16381 := by
  constructor
  · by_cases l : p ≤ 1
    · have alt : p=0 ∨ p=1 := by omega
      rcases alt with rfl | rfl
      · exact False.elim ((by decide : ¬ primes.testBit 0 = true) h)
      · exact False.elim ((by decide : ¬ primes.testBit 1 = true) h)
    · omega
  · by_cases l : p ≤ 16381
    · exact l
    · have le : 2^16382 ≤ 2^p := Nat.pow_le_pow_right (by decide) (by omega)
      have hlt : primes < 2^16382 := by decide +kernel
      have h' := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hlt le)
      rw [h] at h'
      contradiction

theorem marks_factorization {p : Nat} (h : primes.testBit p = true) :
    ∀ a b : Nat, a*b=p → a=1 ∨ b=1 :=
  Bits.unit_factor_of_mark (marks_small h).1 (by decide : 16381<128^2)
    factor_table (marks_small h).2 h

end A154258.SquareProgression
#print axioms A154258.SquareProgression.factor_table
#print axioms A154258.SquareProgression.marks_small
#print axioms A154258.SquareProgression.marks_factorization
