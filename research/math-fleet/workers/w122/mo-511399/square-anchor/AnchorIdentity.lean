/- A common divisor of two linear-factor values divides the difference of
   their coefficients. This supplies the partner test in anchor_square.cpp. -/
namespace W122

theorem difference_of_coefficients {d a b x : Int}
    (ha : d ∣ 1 + a*x) (hb : d ∣ 1 + b*x) : d ∣ a-b := by
  have h : a-b = a*(1+b*x) - b*(1+a*x) := by
    simp [Int.mul_add, Int.mul_left_comm]
    omega
  rw [h]
  exact Int.dvd_sub (Int.dvd_mul_of_dvd_right hb) (Int.dvd_mul_of_dvd_right ha)

theorem square_anchor_partner {d r s x : Int}
    (hr : d ∣ 1 + (r*r-1)*x) (hs : d ∣ 1 + (s*s-1)*x) : d ∣ (r-s)*(r+s) := by
  have h := difference_of_coefficients hr hs
  have ident : (r-s)*(r+s) = (r*r-1)-(s*s-1) := by
    simp [Int.sub_mul, Int.mul_add, Int.mul_comm r s]
    omega
  rw [ident]
  exact h

#print axioms W122.square_anchor_partner
end W122
