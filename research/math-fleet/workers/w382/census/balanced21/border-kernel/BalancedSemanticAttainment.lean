import BalancedAttainment

namespace Erdos142Interval90.BalancedAttainment
open FourTermInterval

/-- Among all ordered pairs of distinct sites, toggling two bits in the parent
can produce a free board only at one-based sites 40 and 44. -/
theorem unique_deletion {i j : Nat} (order : i < j)
    (free : Free (parentBoard ^^^ (2^i ||| 2^j)).testBit 90) : i = 39 ∧ j = 43 := by
  apply only_removal order free
  intro x xi xj occupied
  simp [Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow,Ne.symm xi,Ne.symm xj,occupied]

#print axioms unique_deletion
end Erdos142Interval90.BalancedAttainment
