import Mathlib

namespace Erickson.QuadraticSlice

/-- A monotone slice misses m if a single cut separates strict lower and upper values. -/
theorem excludes_of_cut (f : Nat → Nat) (hf : Monotone f) (m n k : Nat)
    (hl : k = 0 ∨ f (k-1) < m) (hr : n < k ∨ m < f k)
    (x : Nat) (hx : x ≤ n) : f x ≠ m := by
  by_cases h : x < k
  · have hpos : k ≠ 0 := by omega
    have hle : x ≤ k-1 := by omega
    exact ne_of_lt (lt_of_le_of_lt (hf hle) (hl.resolve_left hpos))
  · have hle : k ≤ x := by omega
    have hnk : ¬ n < k := by omega
    exact ne_of_gt (lt_of_lt_of_le (hr.resolve_left hnk) (hf hle))

/-- Completing the square without division or natural subtraction. -/
theorem complete_square (m b k t : Nat)
    (h : 2*m = 2*b + t*t + k*t) :
    8*m + k*k = 8*b + (2*t+k)*(2*t+k) := by
  calc
    8*m + k*k = 4*(2*m) + k*k := by ring
    _ = 4*(2*b+t*t+k*t) + k*k := by rw [h]
    _ = 8*b + (2*t+k)*(2*t+k) := by ring

/-- A discriminant strictly between consecutive squares excludes the quadratic equation. -/
theorem excludes_of_square_gap (m b k s t : Nat)
    (hl : 8*b+s*s < 8*m+k*k)
    (hr : 8*m+k*k < 8*b+(s+1)*(s+1)) :
    2*m ≠ 2*b+t*t+k*t := by
  intro h
  have he := complete_square m b k t h
  by_cases hs : 2*t+k ≤ s
  · have hm := Nat.mul_le_mul hs hs
    omega
  · have hs' : s+1 ≤ 2*t+k := by omega
    have hm := Nat.mul_le_mul hs' hs'
    omega

end Erickson.QuadraticSlice

#print axioms Erickson.QuadraticSlice.excludes_of_cut
#print axioms Erickson.QuadraticSlice.complete_square
#print axioms Erickson.QuadraticSlice.excludes_of_square_gap
