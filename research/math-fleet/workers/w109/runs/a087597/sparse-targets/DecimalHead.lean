import Init

namespace A087597.PolynomialPackets

/-- Decimal packets with arbitrary signed digits give the same test at 20.
The higher decimal places are arbitrary integers on each side. -/
theorem signed_twenty (u t upper signedUpper a b : Int)
    (ha : a = 1 ∨ a = -1) (hb : b = 1 ∨ b = -1) :
    20 ∣ a*u + 10*(b*t) + 100*signedUpper ↔ 20 ∣ u + 10*t + 100*upper := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    simp only [Int.one_mul, Int.neg_mul] <;> omega

/-- After clearing 80, a head starting at the hundreds position cannot
cancel a packet with a nonzero single units digit. -/
theorem single_digit_head (digit power : Int)
    (hd : 0 < digit ∧ digit < 10) (sign : Int) (hs : sign = 1 ∨ sign = -1) :
    ¬ (1600 ∣ 80*(sign*digit) + 800*power) := by
  rcases hs with rfl | rfl <;> simp only [Int.one_mul, Int.neg_mul] <;> omega

/-- At width at least three the head is already zero modulo 1600. -/
theorem multiple_digit_head (packet power : Int) (h : 1600 ∣ 80*packet + 8000*power) :
    20 ∣ packet := by omega

#print axioms A087597.PolynomialPackets.signed_twenty
#print axioms A087597.PolynomialPackets.single_digit_head
#print axioms A087597.PolynomialPackets.multiple_digit_head

end A087597.PolynomialPackets
