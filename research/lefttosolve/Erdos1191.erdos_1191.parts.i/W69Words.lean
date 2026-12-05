import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic

/-! # Ternary words and their six tagged powers in the cubic construction -/

namespace W69Grammar

def zeros (n : ℕ) : List ℕ := List.replicate (6 * n) 0
def wrap (n : ℕ) (w : List ℕ) : List ℕ := zeros n ++ w ++ zeros n
def pair (n : ℕ) : List ℕ := wrap n [1]
def body (b c : ℕ) : List ℕ := [1] ++ pair c ++ [1] ++ pair b ++ [1]
def word (a b c : ℕ) : List ℕ := 1 :: wrap a (body b c)

theorem word_length (a b c : ℕ) : (word a b c).length = 12 * (a+b+c) + 6 := by
  simp [word, wrap, body, pair, zeros]
  omega

/-- Evaluation of the most-significant-digit-first word at base three. -/
theorem word_value (a b c : ℕ) :
    Nat.ofDigits 3 (word a b c).reverse =
      3^(6*a) + 3^(6*(a+b)+1) + 3^(6*(a+2*b)+2) +
      3^(6*(a+2*b+c)+3) + 3^(6*(a+2*b+2*c)+4) +
      3^(6*(2*a+2*b+2*c)+5) := by
  simp [word, wrap, body, pair, zeros, List.reverse_cons, List.reverse_append,
    Nat.ofDigits_append, Nat.ofDigits_cons, two_mul, mul_add, pow_add]
  ring

/-- The grammar words have no leading zero, and their only digits are zero and one. -/
theorem word_canonical (a b c : ℕ) :
    (Nat.digits 3 (Nat.ofDigits 3 (word a b c).reverse)).reverse = word a b c := by
  rw [Nat.digits_ofDigits 3 (by decide)]
  · simp
  · intro d hd
    have h₀₁ : d = 0 ∨ d = 1 := by
      simp [word, wrap, body, pair, zeros] at hd
      tauto
    omega
  · intro h
    simp [word, List.reverse_cons]

end W69Grammar
