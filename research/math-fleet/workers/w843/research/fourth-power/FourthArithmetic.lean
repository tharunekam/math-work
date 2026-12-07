import Density
import OffsetGrid

namespace Fleet687.Bonferroni

/-- The three rank-two blocks have the existing coefficient 871. A fixed bottom wheel
does not affect the degree of the resulting modulus. -/
theorem offset_modulus_degree (x B C D : ℕ) (scale : B^7 ≤ (2*x)^9)
    (modulus : D^384 ≤ (2*C*x)^384*B^871) :
    D^2688 ≤ C^2688*2^10527*x^10527 := by
  calc
    D^2688 = (D^384)^7 := by ring
    _ ≤ ((2*C*x)^384*B^871)^7 := Nat.pow_le_pow_left modulus 7
    _ = (2*C*x)^2688*(B^7)^871 := by ring
    _ ≤ (2*C*x)^2688*((2*x)^9)^871 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 871)
    _ = _ := by ring

theorem fourth_survivor_margin {x q C D : ℝ} (hx : 1≤x) (hq : 0≤q) (hC : 0<C)
    (density : 1 ≤ x*q^16) (modulus : D^2688 ≤ C^2688*2^10527*x^10527) :
    D < (2^20*C*x^4)*q/512 := by
  have xp : 0<x := zero_lt_one.trans_le hx
  have step : (2^176*C^16:ℝ)*x^63 ≤ (2^11*C*x^4*q)^16 := by
    calc
      _ = (2^176*C^16*x^63)*1 := (mul_one _).symm
      _ ≤ (2^176*C^16*x^63)*(x*q^16) := mul_le_mul_of_nonneg_left density (by positivity)
      _ = _ := by ring
  have strict : D^2688 < ((2^20*C*x^4)*q/512)^2688 := by
    calc
      _ ≤ C^2688*2^10527*x^10527 := modulus
      _ ≤ C^2688*2^10527*x^10584 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx (by decide)) (by positivity)
      _ < C^2688*2^29568*x^10584 := by
        have coeff : (2:ℝ)^10527 < 2^29568 := by
          exact_mod_cast Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) (by decide : 10527<29568)
        exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left coeff (pow_pos hC _)) (pow_pos xp _)
      _ = ((2^176*C^16)*x^63)^168 := by ring
      _ ≤ ((2^11*C*x^4*q)^16)^168 := pow_le_pow_left₀ (by positivity) step 168
      _ = _ := by rw [←pow_mul,show (2^20*C*x^4)*q/512=2^11*C*x^4*q by ring]
  by_contra! weak
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) weak 2688)) strict

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.offset_modulus_degree
#print axioms Fleet687.Bonferroni.fourth_survivor_margin
