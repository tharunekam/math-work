prelude
import Half79
import Parity79
import Lower79

namespace Wheel79
/-- The extremal pair of statements before transporting to the registered supremum. -/
theorem exact_cut :
    (∃ a : Nat → Nat, ∀ m, 1 ≤ m → m ≤ 199 →
      ∃ p, p ≤ 79 ∧ PrimeTrial p ∧ m%p = a p%p) ∧
    ¬(∃ a : Nat → Nat, ∀ m, 1 ≤ m → m ≤ 200 →
      ∃ p, p ≤ 79 ∧ PrimeTrial p ∧ m%p = a p%p) :=
  ⟨lower_cover, no_200_from_odd no_half_cover⟩
end Wheel79
#print axioms Wheel79.exact_cut
