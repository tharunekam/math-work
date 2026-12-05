import Endpoints

open OMA.S_oeis_a354457 (a b)

example : a 0 = 1 := A354457Endpoints.a_zero
example : b 0 = 1 := A354457Endpoints.b_zero
example : a 1 = 0 := A354457Endpoints.a_one
example : b 1 = 2 := A354457Endpoints.b_one
example : ∀ n : ℕ, a n = b n ↔ n ≠ 1 := A354457Endpoints.eq_iff_ne_one

#print axioms A354457Endpoints.a_zero
#print axioms A354457Endpoints.b_zero
#print axioms A354457Endpoints.a_one
#print axioms A354457Endpoints.b_one
#print axioms A354457Endpoints.eq_iff_ne_one
