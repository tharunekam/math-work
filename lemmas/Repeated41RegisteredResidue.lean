module
prelude
public import Init.Data.Nat.Dvd
import Init.Omega

public section
namespace Repeated41ForestSplit

/-- Impose the actual registered H2 residue on the ten-prime forest lower bound. -/
theorem no_three_cutoff {a : Nat} (cutoff : 3642 ≤ a) (residue : a%4=2)
    (no3 : ¬3∣a) : 3646 ≤ a := by omega

/-- The next value is attainable in the relaxation consisting only of these
three integer constraints. No unitary-perfect witness is asserted. -/
theorem sharp_residues : (3642 ≤ (3646:Nat)) ∧ (3646:Nat)%4=2 ∧ ¬3∣(3646:Nat) := by decide

end Repeated41ForestSplit
#print axioms Repeated41ForestSplit.no_three_cutoff
#print axioms Repeated41ForestSplit.sharp_residues
