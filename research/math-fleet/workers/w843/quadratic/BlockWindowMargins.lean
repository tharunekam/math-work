import SquareWheel

/-! The strict comparison for the final polynomial survivor window. -/

namespace Fleet687.Bonferroni

theorem fifteenth_survivor_margin (x D q : ℝ) (hx : 2 ≤ x)
    (nonnegD : 0 ≤ D) (nonnegQ : 0 ≤ q) (density : 1 ≤ 4*x*q^2)
    (modulus : D^3 ≤ 2^19*x^43) : D < (2^15*x^15)*q/128 := by
  by_contra fail
  have high : (2^15*x^15)*q ≤ 128*D := by
    have raw := le_of_not_gt fail
    linarith only [raw]
  have x_nonneg : 0 ≤ x := by linarith only [hx]
  have qlower := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) density 3
  have lower : (2^15*x^15)^6 ≤ (128*D)^6*(4*x)^3 := by
    calc
      _ = (2^15*x^15)^6*(1 : ℝ)^3 := by ring
      _ ≤ (2^15*x^15)^6*(4*x*q^2)^3 :=
        mul_le_mul_of_nonneg_left qlower (by positivity)
      _ = ((2^15*x^15)*q)^6*(4*x)^3 := by ring
      _ ≤ (128*D)^6*(4*x)^3 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) high 6) (by positivity)
  have dupper := pow_le_pow_left₀ (by positivity : 0 ≤ D^3) modulus 2
  have upper : (128*D)^6*(4*x)^3 ≤ 2^86*x^89 := by
    calc
      _ = ((128 : ℝ)^6*(4*x)^3)*(D^3)^2 := by ring
      _ ≤ ((128 : ℝ)^6*(4*x)^3)*(2^19*x^43)^2 :=
        mul_le_mul_of_nonneg_left dupper (by positivity)
      _ = _ := by ring
  have factor : 1 < 16*x := by linarith only [hx]
  have x_pos : 0 < x := by linarith only [hx]
  have strict : 2^86*x^89 < (2^15*x^15)^6 := by
    calc
      _ < (2^86*x^89)*(16*x) := lt_mul_of_one_lt_right (by positivity) factor
      _ = _ := by ring
  exact (not_le_of_gt strict) (lower.trans upper)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.fifteenth_survivor_margin
