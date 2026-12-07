import FifthOrders
import Density

namespace Fleet687.Bonferroni

theorem fifth_first_modulus (x B D : ℕ) (scale : B^4 ≤ (2*x)^5)
    (modulus : D^384 ≤ 2^384*x^384*B^1159) : D^1536 ≤ 2^7331*x^7331 := by
  calc
    D^1536 = (D^384)^4 := by ring
    _ ≤ (2^384*x^384*B^1159)^4 := Nat.pow_le_pow_left modulus 4
    _ = (2^1536*x^1536)*(B^4)^1159 := by ring
    _ ≤ (2^1536*x^1536)*((2*x)^5)^1159 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 1159)
    _ = _ := by ring

theorem fifth_second_modulus (x B D : ℕ) (scale : B^2 ≤ (2*x)^3)
    (modulus : D^384 ≤ 2^384*x^384*B^967) : D^768 ≤ 2^3669*x^3669 := by
  calc
    D^768 = (D^384)^2 := by ring
    _ ≤ (2^384*x^384*B^967)^2 := Nat.pow_le_pow_left modulus 2
    _ = (2^768*x^768)*(B^2)^967 := by ring
    _ ≤ (2^768*x^768)*((2*x)^3)^967 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 967)
    _ = _ := by ring

theorem fifth_third_modulus (x B D : ℕ) (scale : B^25 ≤ (2*x)^43)
    (modulus : D^384 ≤ 2^384*x^384*B^871) : D^9600 ≤ 2^47053*x^47053 := by
  calc
    D^9600 = (D^384)^25 := by ring
    _ ≤ (2^384*x^384*B^871)^25 := Nat.pow_le_pow_left modulus 25
    _ = (2^9600*x^9600)*(B^25)^871 := by ring
    _ ≤ (2^9600*x^9600)*((2*x)^43)^871 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 871)
    _ = _ := by ring

theorem fifth_fourth_modulus (x B D : ℕ) (scale : B^100 ≤ (2*x)^183)
    (modulus : D^384 ≤ 2^384*x^384*B^823) : D^38400 ≤ 2^189009*x^189009 := by
  calc
    D^38400 = (D^384)^100 := by ring
    _ ≤ (2^384*x^384*B^823)^100 := Nat.pow_le_pow_left modulus 100
    _ = (2^38400*x^38400)*(B^100)^823 := by ring
    _ ≤ (2^38400*x^38400)*((2*x)^183)^823 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 823)
    _ = _ := by ring

theorem fifth_fifth_modulus (x B D : ℕ) (scale : B^20 ≤ (2*x)^39)
    (modulus : D^384 ≤ 2^384*x^384*B^775) : D^7680 ≤ 2^37905*x^37905 := by
  calc
    D^7680 = (D^384)^20 := by ring
    _ ≤ (2^384*x^384*B^775)^20 := Nat.pow_le_pow_left modulus 20
    _ = (2^7680*x^7680)*(B^20)^775 := by ring
    _ ≤ (2^7680*x^7680)*((2*x)^39)^775 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 775)
    _ = _ := by ring

theorem fifth_last_modulus (x B D : ℕ) (scale : B^1 ≤ (2*x)^2)
    (modulus : D^384 ≤ 2^384*x^384*B^583) : D^384 ≤ 2^1550*x^1550 := by
  calc
    D^384 = (D^384)^1 := by ring
    _ ≤ (2^384*x^384*B^583)^1 := Nat.pow_le_pow_left modulus 1
    _ = (2^384*x^384)*(B^1)^583 := by ring
    _ ≤ (2^384*x^384)*((2*x)^2)^583 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 583)
    _ = _ := by ring

theorem fifth_margin {x q D : ℝ} (hx : 1≤x) (hq : 0≤q)
    (density : 1≤x*q^16) (t e : ℕ) (positive : 0<t)
    (modulus : D^(16*t)≤2^e*x^e) (degree : e≤79*t) :
    D < (2^18*x^5)*q/512 := by
  have xp : 0<x := lt_of_lt_of_le zero_lt_one hx
  have lower : (2^144:ℝ)*x^79 ≤ ((2^9:ℝ)*x^5*q)^16 := by
    calc
      _ = (2^144*x^79)*1 := (mul_one _).symm
      _ ≤ (2^144*x^79)*(x*q^16) := mul_le_mul_of_nonneg_left density (by positivity)
      _ = _ := by ring
  have gap : e < 144*t := by omega
  have coeff : (2:ℝ)^e < (2:ℝ)^(144*t) := by
    exact_mod_cast Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) gap
  have strict : D^(16*t) < ((2^18*x^5)*q/512)^(16*t) := by
    calc
      _ ≤ (2:ℝ)^e*x^e := modulus
      _ ≤ (2:ℝ)^e*x^(79*t) := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx degree) (by positivity)
      _ < (2:ℝ)^(144*t)*x^(79*t) := mul_lt_mul_of_pos_right coeff (pow_pos xp _)
      _ = ((2^144:ℝ)*x^79)^t := by rw [mul_pow,←pow_mul,←pow_mul]
      _ ≤ (((2^9:ℝ)*x^5*q)^16)^t := pow_le_pow_left₀ (by positivity) lower t
      _ = _ := by rw [←pow_mul,show (2^18*x^5)*q/512=2^9*x^5*q by ring]
  by_contra! weak
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) weak (16*t))) strict

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.fifth_first_modulus
#print axioms Fleet687.Bonferroni.fifth_second_modulus
#print axioms Fleet687.Bonferroni.fifth_third_modulus
#print axioms Fleet687.Bonferroni.fifth_fourth_modulus
#print axioms Fleet687.Bonferroni.fifth_fifth_modulus
#print axioms Fleet687.Bonferroni.fifth_last_modulus
#print axioms Fleet687.Bonferroni.fifth_margin
