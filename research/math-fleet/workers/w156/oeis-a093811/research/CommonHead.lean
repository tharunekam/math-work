import Init

namespace A093811.AllWidths

/-- The product of the decimal digits of a natural below 100, including the
empty product at zero. Only quotients of mantissas below 100 occur below. -/
def twoDigitProduct (n : Nat) : Nat :=
  if n = 0 then 1 else if n < 10 then n else n / 10 * (n % 10)

/-- Sum the products for cofactors 1 through q, using one common mantissa y. -/
def head (y : Nat) : Nat → Nat
  | 0 => 0
  | q + 1 => head y q + twoDigitProduct (y / (q + 1))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
/-- The exact finite maximum holds with the same y for all 99 cofactors. -/
theorem common_head_maximum : ∀ i : Fin 90,
    head (10 + i.val) 99 ≤ 352 ∧ (head (10 + i.val) 99 = 352 ↔ 10 + i.val = 99) := by
  decide +kernel

/-- The six-digit band has four disjoint cofactor intervals and a residual. -/
theorem six_digit_envelope :
    352 * 9^4 + 100 * 9^4 + 200 * (4 * 9^3) + 400 * (2 * 9^3) +
      200 * 9^3 + (45 + 45^2 + 45^3) = 4370967 ∧ 4370967 < 9^7 := by
  decide +kernel

/-- The single middle decade for width seven, after multiplying by 162·9⁷. -/
theorem seven_digit_envelope :
    2 * 352 * 9^7 + 325 * 9^7 + 162 * 4193820 < 9 * 162 * 9^7 := by
  decide +kernel

/-- The geometric tail for widths at least eight, after multiplying by 648·9⁸. -/
theorem large_width_envelope :
    8 * 352 * 9^8 + 9 * 325 * 9^8 + 648 * 4193820 < 9 * 648 * 9^8 := by
  decide +kernel

#print axioms common_head_maximum
#print axioms six_digit_envelope
#print axioms seven_digit_envelope
#print axioms large_width_envelope

end A093811.AllWidths
