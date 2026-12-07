import TenthArithmetic

/-! Explicit constants for the five-outer-block ninth-power sieve. -/

namespace Fleet687.Bonferroni

theorem ninth_quartic_lower {U : ℝ} (lower : 99/200-((49:ℝ)/50)^3/6 ≤ U) :
    1/3 ≤ U := (by norm_num : (1:ℝ)/3 ≤ 99/200-(49/50)^3/6).trans lower

theorem ninth_quartic_loss {S E U : ℝ} (positive : 0 ≤ S) (mass : S ≤ 49/50)
    (fifth : 120*E ≤ S^5) (upper : 1/3 ≤ U) : E/U ≤ ((49:ℝ)/50)^5/40 := by
  have uPos : 0 < U := lt_of_lt_of_le (by norm_num) upper
  apply (div_le_iff₀ uPos).mpr
  have power := pow_le_pow_left₀ positive mass 5
  have product := mul_le_mul_of_nonneg_left upper (show 0 ≤ ((49:ℝ)/50)^5/40 by norm_num)
  linarith only [fifth,power,product]

theorem ninth_relative_budget :
    3*(((49:ℝ)/50)^3/(6*(99/200))) + 2*((49/50)^5/40) +
      2*(81/256)*(3/56)^2/(1-3/56) < 511/512 := by norm_num

/-- Cubed density across the two invertible residue classes modulo six.
Multiplication over y = 6k telescopes the right and left endpoints. -/
theorem sixth_wheel_pair (y : ℝ) (positive : 0 ≤ y) :
    (y+1)/(y+7) ≤ (((y+4)/(y+5))*((y+6)/(y+7)))^3 := by
  have five : y+5 ≠ 0 := by linarith
  have seven : y+7 ≠ 0 := by linarith
  have identity : (((y+4)/(y+5))*((y+6)/(y+7)))^3 - (y+1)/(y+7) =
      (7699+5730*y+1593*y^2+196*y^3+9*y^4)/((y+5)^3*(y+7)^3) := by
    field_simp [five,seven]
    ring
  apply sub_nonneg.mp
  rw [identity]
  positivity

theorem ninth_window_margin {x q D : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^24 ≤ 2^110*x^206) :
    D < (2^16*x^9)*q/512 := by
  have xpos : 0 < x := by linarith only [hx]
  have q8 : 1 ≤ (108*x*q^3)^8 := by
    calc (1:ℝ) = 1^8 := by norm_num
         _ ≤ (108*x*q^3)^8 := pow_le_pow_left₀ (by norm_num) density 8
  have x2 : 1 ≤ x^2 := by
    calc (1:ℝ) = 1^2 := by norm_num
         _ ≤ x^2 := pow_le_pow_left₀ (by norm_num) hx 2
  have x206 : 0 < x^206 := pow_pos xpos _
  have x208 : x^206 ≤ x^208 := by
    calc x^206 = x^206*1 := (mul_one _).symm
         _ ≤ x^206*x^2 := mul_le_mul_of_nonneg_left x2 x206.le
         _ = x^208 := by ring
  have multiply := mul_le_mul_of_nonneg_left q8 (show 0 ≤ x^208 by positivity)
  have strict : D^24 < ((2^16*x^9)*q/512)^24 := by
    nlinarith only [modulus,x206,x208,multiply]
  by_contra! weak
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) weak 24)) strict

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.ninth_quartic_lower
#print axioms Fleet687.Bonferroni.ninth_quartic_loss
#print axioms Fleet687.Bonferroni.ninth_relative_budget
#print axioms Fleet687.Bonferroni.sixth_wheel_pair
#print axioms Fleet687.Bonferroni.ninth_window_margin
