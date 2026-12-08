import Init

namespace PrimitiveSelector

/-- At selector depth two the crude two-chain bound already fits below 3^250. -/
theorem depth_two_modulus {M : Nat}
    (h : M ≤ 72*5^5*7^2*31^2*5^(2*(7+31))) : M < 3^250 := by
  exact Nat.lt_of_le_of_lt h (by decide)

/-- At depth one the concrete CRT spacing permits no exponent as large as 18. -/
theorem depth_one_shell {x y : Nat}
    (hx : x < 3^10 + 72*125*49*961) (hy : y < 72*125*49*961) :
    10+x^2+y^2 < 25^18 := by
  have ax := Nat.pow_le_pow_left (Nat.le_of_lt hx) 2
  have ay := Nat.pow_le_pow_left (Nat.le_of_lt hy) 2
  have upper : 10+(3^10 + 72*125*49*961)^2+(72*125*49*961)^2 < 25^18 := by decide
  exact Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.add_le_add_left ax 10) ay) upper

#print axioms depth_two_modulus
#print axioms depth_one_shell
end PrimitiveSelector
