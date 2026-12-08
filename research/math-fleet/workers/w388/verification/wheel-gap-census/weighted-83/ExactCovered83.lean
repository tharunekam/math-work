prelude
import Half83
import Parity83
import Lower83

namespace Wheel83
/-- The extremal pair of statements before transporting to the registered supremum. -/
theorem exact_cut :
    (∃ a : Nat → Nat, ∀ m, 1 ≤ m → m ≤ 215 →
      ∃ p, p ≤ 83 ∧ PrimeTrial p ∧ m%p = a p%p) ∧
    ¬(∃ a : Nat → Nat, ∀ m, 1 ≤ m → m ≤ 216 →
      ∃ p, p ≤ 83 ∧ PrimeTrial p ∧ m%p = a p%p) :=
  ⟨lower_cover, no_216_from_odd no_half_cover⟩
end Wheel83
#print axioms Wheel83.exact_cut
