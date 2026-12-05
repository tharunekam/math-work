prelude
import Init.Tactics
import Init.Omega
import Init.Data.Nat.Lemmas
import Init.Data.Nat.Div.Basic

namespace OMA.A093811RangeArithmetic
theorem upper_mul (a l : Nat) (hl : 0<l) : a ≤ ((a+l-1)/l)*l := by
  have rem := Nat.mod_lt (a+l-1) hl
  have split := Nat.mod_add_div (a+l-1) l
  rw [Nat.mul_comm l] at split
  omega
end OMA.A093811RangeArithmetic
