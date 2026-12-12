import Mathlib

namespace Fleet661StrongSupport

theorem support_budget (D N S B : ℝ)
    (hD : D ≤ N*S) (hN : 0 ≤ N) (hS : S ≤ B) :
    D ≤ N*B :=
  hD.trans (mul_le_mul_of_nonneg_left hS hN)

theorem attained_far_pair_norm (v P : ℤ) :
    P^2+(2*v-P)^2 = (-P)^2+(2*v-P)^2 := by ring

theorem clean_far_pair_expansion (u v : ℤ) :
    let P := u^2+v^2
    (u-(u-P))^2+(v-(-v+P))^2 =
      (u-(u+P))^2+(v-(-v+P))^2 := by
  dsimp
  ring

end Fleet661StrongSupport
