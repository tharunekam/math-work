import TerminalModulus
import SixthWheel

namespace Fleet687.Bonferroni

theorem seventh_small_modulus (x B D : ℕ) (scale : B^10 ≤ (2*x)^13)
    (modulus : D^24 ≤ 2^24*x^72*B^67) : D^240 ≤ 2^1111*x^1591 := by
  calc
    D^240 = (D^24)^10 := by ring
    _ ≤ (2^24*x^72*B^67)^10 := Nat.pow_le_pow_left modulus 10
    _ = (2^240*x^720)*(B^10)^67 := by ring
    _ ≤ (2^240*x^720)*((2*x)^13)^67 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 67)
    _ = _ := by ring

theorem seventh_middle_modulus (x B D : ℕ) (scale : B^3 ≤ (2*x)^5)
    (modulus : D^24 ≤ 2^24*x^24*B^79) : D^72 ≤ 2^467*x^467 := by
  calc
    D^72 = (D^24)^3 := by ring
    _ ≤ (2^24*x^24*B^79)^3 := Nat.pow_le_pow_left modulus 3
    _ = (2^72*x^72)*(B^3)^79 := by ring
    _ ≤ (2^72*x^72)*((2*x)^5)^79 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 79)
    _ = _ := by ring

private theorem seventh_margin {x q D : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q)
    (density : 1 ≤ 108*x*q^3) (t c d : ℕ)
    (modulus : D^(3*t) ≤ 2^c*x^d) (deg : d ≤ 20*t)
    (coeff : (2:ℝ)^c < (2^27/108)^t) : D < (2^18*x^7)*q/512 := by
  have xPos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have step : (2^27/108:ℝ)*x^20 ≤ (2^9*x^7*q)^3 := by
    calc
      _ = ((2^27/108)*x^20)*1 := (mul_one _).symm
      _ ≤ ((2^27/108)*x^20)*(108*x*q^3) :=
        mul_le_mul_of_nonneg_left density (by positivity)
      _ = _ := by ring
  have strict : D^(3*t) < ((2^18*x^7)*q/512)^(3*t) := by
    calc
      _ ≤ (2:ℝ)^c*x^d := modulus
      _ ≤ (2:ℝ)^c*x^(20*t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx deg) (by positivity)
      _ < (2^27/108:ℝ)^t*x^(20*t) :=
        mul_lt_mul_of_pos_right coeff (pow_pos xPos _)
      _ = ((2^27/108)*x^20)^t := by rw [mul_pow,← pow_mul]
      _ ≤ ((2^9*x^7*q)^3)^t := pow_le_pow_left₀ (by positivity) step t
      _ = _ := by rw [← pow_mul,show (2^18*x^7)*q/512=2^9*x^7*q by ring]
  by_contra! weak
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) weak (3*t))) strict

theorem seventh_small_margin {x q D : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^240 ≤ 2^1111*x^1591) :
    D < (2^18*x^7)*q/512 :=
  seventh_margin hx hq density 80 1111 1591 modulus (by decide) (by norm_num)

theorem seventh_middle_margin {x q D : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^72 ≤ 2^467*x^467) :
    D < (2^18*x^7)*q/512 :=
  seventh_margin hx hq density 24 467 467 modulus (by decide) (by norm_num)

theorem seventh_high_margin {x q D : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^24 ≤ 2^110*x^158) :
    D < (2^18*x^7)*q/512 :=
  seventh_margin hx hq density 8 110 158 modulus (by decide) (by norm_num)

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.seventh_small_modulus
#print axioms Fleet687.Bonferroni.seventh_middle_modulus
#print axioms Fleet687.Bonferroni.seventh_small_margin
#print axioms Fleet687.Bonferroni.seventh_middle_margin
#print axioms Fleet687.Bonferroni.seventh_high_margin
