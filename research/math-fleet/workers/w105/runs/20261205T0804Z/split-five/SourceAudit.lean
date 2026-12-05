import SplitFive

namespace A308734ExactAudit

local notation "ℕ" => Nat
def A (n : ℕ) : Prop :=
  ∃ a b c d x y : ℕ, n = (2 ^ a * 3 ^ b) ^ 2 + (2 ^ c * 5 ^ d) ^ 2 + x ^ 2 + y ^ 2

example (n : Nat) : A n = A308734SplitFive.Represented n := rfl

theorem full_normal_form (n : Nat) :
    A n ↔ ∃ a b k m : Nat, 0 < m ∧ m % 25 ≠ 0 ∧
      n = (2^a * 3^b)^2 + 25^k*m ∧
      (A308734SplitFive.Ternary m ∨
        ∃ j, 1 ≤ j ∧ j ≤ k ∧ A308734SplitFive.Pure (25^j*m)) :=
  A308734SplitFive.represented_iff_five_core n

theorem quadratic_family (a b c r t : Nat) :
    A ((2^a * 3^b)^2 + 5^r * (t^2 + 5 * (2^c)^2)) :=
  A308734SplitFive.five_dilation_family a b c r t

#print axioms full_normal_form
#print axioms quadratic_family

end A308734ExactAudit
