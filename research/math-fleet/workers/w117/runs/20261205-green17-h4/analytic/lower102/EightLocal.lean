import NoSparse
import LowerLocal

namespace Green17Lower102

theorem eight_in_102 (f : Nat → Bool)
    (free : ∀ a d, 0 < d → a+2*d < 102 →
      f a = true → f (a+d) = true → f (a+2*d) = true → False)
    (hit : ∀ a d, 0 < d → a+16*d < 102 → ∃ t : Nat, t < 17 ∧ f (a+t*d) = true) :
    ∃ xs : List Nat, xs.length=8 ∧ xs.Nodup ∧ ∀ j ∈ xs, j<102 ∧ f j=true :=
  eight_witnesses no_sparse f free hit

#print axioms eight_in_102
end Green17Lower102
