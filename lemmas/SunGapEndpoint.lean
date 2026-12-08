prelude
import lemmas.SunStrictOffsetBound
import lemmas.SunSharpSlack

namespace SunGapEndpoint
open SunPrimitiveOffsetSharp SunStrictOffsetBound

/-- The exact strict ceiling and its cofinal attainment to arbitrary rational
precision on represented seven-mod-eight inputs, expressed in natural numbers. -/
theorem sharp_endpoint :
    (∀ n M : Nat, 2≤n → IsMaximum n M → 100*(n-M)<59*n) ∧
    (∀ t K : Nat, 0<t → ∃ n M, K<n ∧ n%8=7 ∧ Represented n ∧ IsMaximum n M ∧
      59*t*n<100*t*(n-M)+n) :=
  ⟨fun _ _ => strict_upper,SunSharpSlack.arbitrarily_large_sharp⟩

#print axioms sharp_endpoint
end SunGapEndpoint
