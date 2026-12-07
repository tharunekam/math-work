import NinthArithmetic

/-! Constants for the eighth-power estimate obtained by distinguishing the last prime-block width. -/

namespace Fleet687.Bonferroni

theorem eighth_small_modulus (x B D : ℕ) (scale : B^3 ≤ (2*x)^5)
    (modulus : D^24 ≤ 2^24*x^72*B^67) : D^72 ≤ 2^407*x^551 := by
  calc
    D^72 = (D^24)^3 := by ring
    _ ≤ (2^24*x^72*B^67)^3 := Nat.pow_le_pow_left modulus 3
    _ = (2^72*x^216)*(B^3)^67 := by ring
    _ ≤ (2^72*x^216)*((2*x)^5)^67 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 67)
    _ = _ := by ring

theorem eighth_large_modulus (x D : ℕ) (hx : 1 ≤ x) (modulus : D^24 ≤ 2^110*x^158) :
    D^72 ≤ 2^407*x^551 := by
  calc
    D^72 = (D^24)^3 := by ring
    _ ≤ (2^110*x^158)^3 := Nat.pow_le_pow_left modulus 3
    _ = 2^330*x^474 := by ring
    _ ≤ 2^407*x^551 := Nat.mul_le_mul (by decide)
      (Nat.pow_le_pow_right hx (by decide : 474 ≤ 551))

theorem eighth_window_margin {x q D : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^72 ≤ 2^407*x^551) :
    D < (2^17*x^8)*q/512 := by
  have xpos : 0 < x := by linarith only [hx]
  have densityPower : 1 ≤ (108*x*q^3)^24 := by
    calc (1:ℝ) = 1^24 := by norm_num
         _ ≤ (108*x*q^3)^24 := pow_le_pow_left₀ (by norm_num) density 24
  have x551 : 0 < x^551 := pow_pos xpos _
  have growth : x^551 ≤ x^552 := by
    calc x^551 = x^551*1 := (mul_one _).symm
         _ ≤ x^551*x := mul_le_mul_of_nonneg_left hx x551.le
         _ = x^552 := by ring
  have multiply := mul_le_mul_of_nonneg_left densityPower (show 0 ≤ x^552 by positivity)
  have strict : D^72 < ((2^17*x^8)*q/512)^72 := by
    nlinarith only [modulus,x551,growth,multiply]
  by_contra! weak
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) weak 72)) strict

theorem tiny_outer_error : (3:ℝ)/10 ≤ ((49:ℝ)/50)^3/(6*(99/200)) := by norm_num

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.eighth_small_modulus
#print axioms Fleet687.Bonferroni.eighth_large_modulus
#print axioms Fleet687.Bonferroni.eighth_window_margin
#print axioms Fleet687.Bonferroni.tiny_outer_error
