module
prelude
public import Init.Data.Nat.Lemmas
public section

namespace W50.PencilBounds

theorem monotone_endpoint_budget {t m k n : Nat}
    (hT : t ≤ m) (large : (2+2*(m*(2*k)))^2 ≤ n) :
    (2+2*(t*(2*k)))^2 ≤ n :=
  Nat.le_trans
    (Nat.pow_le_pow_left
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right (2*k) hT)) 2) 2)
    large

theorem doubled_radius_budget {sites images options k : Nat}
    (count : sites ≤ 2*images) (hi : images ≤ options*options)
    (few : options ≤ k+1) : sites ≤ 2*((k+1)*(k+1)) :=
  Nat.le_trans count (Nat.mul_le_mul_left 2 (Nat.le_trans hi (Nat.mul_le_mul few few)))

end W50.PencilBounds
#print axioms W50.PencilBounds.monotone_endpoint_budget
#print axioms W50.PencilBounds.doubled_radius_budget

