import Repeated41Tail1913Certificates

/-! Factor-free evidence on the four coprime, normalized Aurifeuillian
components of the two remaining binary indices. -/

namespace Repeated41TailWingArithmeticD20

open Repeated41Tail1913Certificates

set_option maxRecDepth 32768
set_option maxHeartbeats 0
set_option exponentiation.threshold 6000

def minusWing (d : Nat) := 2^d - 2^((d+1)/2) + 1
def plusWing (d : Nat) := 2^d + 2^((d+1)/2) + 1
def left2657 := minusWing 2657
def right2657 := plusWing 2657 / 5
def left2659 := minusWing 2659 / 5
def right2659 := plusWing 2659

/-- The reduced base-three Fermat residue, using binary modular exponentiation. -/
def residue (n : Nat) := powLoop n 3 2662 (n-1)

/-- All inputs and lengths needed to interpret one closed Fermat gcd. -/
def Witness (n : Nat) : Prop :=
  1 < n ∧ n % 3 = 1 ∧ n-1 < 2^2662 ∧ Nat.gcd n (residue n + n - 1) = 1

private instance (n : Nat) : Decidable (Witness n) := by unfold Witness; infer_instance

theorem witness_left2657 : Witness left2657 := by decide +kernel
theorem witness_right2657 : Witness right2657 := by decide +kernel
theorem witness_left2659 : Witness left2659 := by decide +kernel
theorem witness_right2659 : Witness right2659 := by decide +kernel

theorem residue_correct {n : Nat} (h : Witness n) : residue n = 3^(n-1) % n :=
  powLoop_correct n 3 2662 (n-1) h.2.2.1

theorem components2657 : 5 * left2657 * right2657 = 4^2657 + 1 ∧
    Nat.gcd left2657 right2657 = 1 ∧ left2657 % 7 = 4 ∧ right2657 % 7 = 4 := by
  decide +kernel

theorem components2659 : 5 * left2659 * right2659 = 4^2659 + 1 ∧
    Nat.gcd left2659 right2659 = 1 ∧ left2659 % 7 = 3 ∧ right2659 % 7 = 5 := by
  decide +kernel

end Repeated41TailWingArithmeticD20

#print axioms Repeated41TailWingArithmeticD20.witness_left2657
#print axioms Repeated41TailWingArithmeticD20.witness_right2657
#print axioms Repeated41TailWingArithmeticD20.witness_left2659
#print axioms Repeated41TailWingArithmeticD20.witness_right2659
#print axioms Repeated41TailWingArithmeticD20.residue_correct
#print axioms Repeated41TailWingArithmeticD20.components2657
#print axioms Repeated41TailWingArithmeticD20.components2659
