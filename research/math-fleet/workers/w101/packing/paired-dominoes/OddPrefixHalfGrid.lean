import Mathlib

namespace W101.HalfGrid

def lower (x : ℕ) := x / 2
def upper (x : ℕ) := (x + 1) / 2

theorem endpoints_mono {a b : ℕ} (h : a ≤ b) :
    lower a ≤ lower b ∧ upper a ≤ upper b := by
  unfold lower upper
  omega

theorem even_extent (x k : ℕ) :
    lower (x + 2*k) = lower x + k ∧
    upper (x + 2*k) = upper x + k := by
  unfold lower upper
  omega

theorem odd_extent (x k : ℕ) :
    (lower (x + (2*k+1)) - lower x, upper (x + (2*k+1)) - upper x) =
      if x % 2 = 0 then (k, k+1) else (k+1, k) := by
  unfold lower upper
  split <;> apply Prod.ext <;> simp only <;> omega

theorem common_boundary (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) :
    (lower b - lower a) + (lower c - lower b) = lower c - lower a ∧
    (upper b - upper a) + (upper c - upper b) = upper c - upper a := by
  have h := endpoints_mono hab
  have k := endpoints_mono hbc
  omega

#print axioms endpoints_mono
#print axioms even_extent
#print axioms odd_extent
#print axioms common_boundary

end W101.HalfGrid
