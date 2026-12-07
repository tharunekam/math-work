module
public import Init

@[expose] public section

namespace Erdos28.RepresentationTail

/-- The nonnegative quadratic excess at counts at least six. -/
def excess (r : Nat) : Nat := if 6 ≤ r then (r-2)*(r-4) else 0

/-- Only the odd counts 1, 3 and 5 require a signed correction. -/
theorem pointwiseIdentity (r : Nat) :
    r*r + (if 0 < r then 8 else 0) + (if r = 3 then 1 else 0) =
      6*r + excess r + (if r = 1 ∨ r = 5 then 3 else 0) := by
  by_cases hr : 6 ≤ r
  · have hp : 0 < r := by omega
    have h3 : r ≠ 3 := by omega
    have h15 : ¬(r = 1 ∨ r = 5) := by omega
    simp only [excess, if_pos hr, if_pos hp, if_neg h3, if_neg h15, Nat.add_zero]
    have h2 : r-2 = (r-6)+4 := by omega
    have h4 : r-4 = (r-6)+2 := by omega
    have h6 : r = (r-6)+6 := by omega
    generalize h : r-6 = k at h2 h4 h6
    rw [h2, h4, h6]
    simp only [Nat.mul_add, Nat.add_mul]
    omega
  · have h : r=0 ∨ r=1 ∨ r=2 ∨ r=3 ∨ r=4 ∨ r=5 := by omega
    rcases h with h|h|h|h|h|h <;> subst r <;> decide

theorem exactSlack :
    2 * 26585 = 2 * 24000 + 11 * 470 ∧
    800 + 2 * 47 < 1000 := by decide

#print axioms pointwiseIdentity
#print axioms exactSlack

end Erdos28.RepresentationTail
