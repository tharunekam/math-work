import Init

namespace W102.SidonHoles

/-- The eight possible weights obtained from three layer sizes with total 27. -/
theorem small_layer_weights (u v : Fin 9) :
    let a : Int := (u.val : Int) - 4
    let b : Int := (v.val : Int) - 4
    let w := a*a + a*b + b*b
    w ≤ 13 → w = 0 ∨ w = 1 ∨ w = 3 ∨ w = 4 ∨ w = 7 ∨ w = 9 ∨ w = 12 ∨ w = 13 := by
  revert u v
  decide

/-- The on- and off-centroid second-moment lower bounds are incompatible with a nonzero centroid. -/
theorem centroid_moment_contradiction (z m t f : Int)
    (hz : 0 < z) (hm : 2*m = 3*z-1) (ht : 26*z ≤ t)
    (hf : f = 351*z)
    (lower : 2*t + 18*(39*z) - 91*(3*z) - 81*m ≤ f) : False := by
  omega

/-- Counting words of weights 3, 9 and 12 forces exactly the stated number of weight-three words. -/
theorem three_weight_moments (a b c z : Int)
    (number : 2*(a+b+c) = 9*z-1)
    (first : 3*a+9*b+12*c = 39*z)
    (second : 9*a+81*b+144*c = 351*z) : 3*a = z-3 := by
  omega

/-- A rank-two or larger quotient cannot have every nonzero form of weight nine on ten columns. -/
theorem constant_weight_quotient_bound (q k : Nat) (rank : 3 ≤ q) (cols : k ≤ 10)
    (count : 2*k*q + 9 = 27*q) : False := by
  have t : 2*k*q ≤ 20*q :=
    Nat.mul_le_mul_right q (Nat.mul_le_mul_left 2 cols)
  omega

end W102.SidonHoles
