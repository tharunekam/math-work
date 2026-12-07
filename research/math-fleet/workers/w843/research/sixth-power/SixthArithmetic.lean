import SixthOrders
import SixthWheel

namespace Fleet687.Bonferroni

theorem sixth_small_modulus (x B D : ℕ) (scale : B^10 ≤ (2*x)^11)
    (modulus : D^384 ≤ 2^384*x^384*B^1543) : D^3840 ≤ 2^20813*x^20813 := by
  calc
    D^3840 = (D^384)^10 := by ring
    _ ≤ (2^384*x^384*B^1543)^10 := Nat.pow_le_pow_left modulus 10
    _ = (2^3840*x^3840)*(B^10)^1543 := by ring
    _ ≤ (2^3840*x^3840)*((2*x)^11)^1543 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 1543)
    _ = _ := by ring

theorem sixth_middle_modulus (x B D : ℕ) (scale : B^2 ≤ (2*x)^3)
    (modulus : D^384 ≤ 2^384*x^384*B^1159) : D^768 ≤ 2^4245*x^4245 := by
  calc
    D^768 = (D^384)^2 := by ring
    _ ≤ (2^384*x^384*B^1159)^2 := Nat.pow_le_pow_left modulus 2
    _ = (2^768*x^768)*(B^2)^1159 := by ring
    _ ≤ (2^768*x^768)*((2*x)^3)^1159 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 1159)
    _ = _ := by ring

theorem sixth_high_modulus (x B D : ℕ) (scale : B^1 ≤ (2*x)^2)
    (modulus : D^384 ≤ 2^384*x^384*B^871) : D^384 ≤ 2^2126*x^2126 := by
  calc
    D^384 = (D^384)^1 := by ring
    _ ≤ (2^384*x^384*B^871)^1 := Nat.pow_le_pow_left modulus 1
    _ = (2^384*x^384)*(B^1)^871 := by ring
    _ ≤ (2^384*x^384)*((2*x)^2)^871 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 871)
    _ = _ := by ring

private theorem sixth_margin {x q D : ℝ} (hx : 1 ≤ x) (hq : 0 ≤ q)
    (density : 1 ≤ 108*x*q^3) (t c d : ℕ)
    (modulus : D^(3*t) ≤ 2^c*x^d) (deg : d ≤ 17*t)
    (coeff : (2:ℝ)^c < (2^27/108)^t) : D < (2^18*x^6)*q/512 := by
  have xPos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have step : (2^27/108:ℝ)*x^17 ≤ (2^9*x^6*q)^3 := by
    calc
      _ = ((2^27/108)*x^17)*1 := (mul_one _).symm
      _ ≤ ((2^27/108)*x^17)*(108*x*q^3) :=
        mul_le_mul_of_nonneg_left density (by positivity)
      _ = _ := by ring
  have strict : D^(3*t) < ((2^18*x^6)*q/512)^(3*t) := by
    calc
      _ ≤ (2:ℝ)^c*x^d := modulus
      _ ≤ (2:ℝ)^c*x^(17*t) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hx deg) (by positivity)
      _ < (2^27/108:ℝ)^t*x^(17*t) :=
        mul_lt_mul_of_pos_right coeff (pow_pos xPos _)
      _ = ((2^27/108)*x^17)^t := by rw [mul_pow,← pow_mul]
      _ ≤ ((2^9*x^6*q)^3)^t := pow_le_pow_left₀ (by positivity) step t
      _ = _ := by rw [← pow_mul,show (2^18*x^6)*q/512=2^9*x^6*q by ring]
  by_contra! weak
  exact (not_lt_of_ge (pow_le_pow_left₀ (by positivity) weak (3*t))) strict

private theorem sixth_constant {c t : ℕ} (strict : c<20*t) :
    (2:ℝ)^c < (2^27/108)^t := by
  calc
    _ < (2:ℝ)^(20*t) := by
      exact_mod_cast Nat.pow_lt_pow_right (by decide : 1<(2:ℕ)) strict
    _ = ((2:ℝ)^20)^t := pow_mul ..
    _ ≤ _ := pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ)^20≤2^27/108) t

theorem sixth_small_margin {x q D : ℝ} (hx : 1≤x) (hq : 0≤q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^3840 ≤ 2^20813*x^20813) :
    D < (2^18*x^6)*q/512 :=
  sixth_margin hx hq density 1280 20813 20813 modulus (by decide) (sixth_constant (by decide))

theorem sixth_middle_margin {x q D : ℝ} (hx : 1≤x) (hq : 0≤q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^768 ≤ 2^4245*x^4245) :
    D < (2^18*x^6)*q/512 :=
  sixth_margin hx hq density 256 4245 4245 modulus (by decide) (sixth_constant (by decide))

theorem sixth_high_margin {x q D : ℝ} (hx : 1≤x) (hq : 0≤q)
    (density : 1 ≤ 108*x*q^3) (modulus : D^384 ≤ 2^2126*x^2126) :
    D < (2^18*x^6)*q/512 :=
  sixth_margin hx hq density 128 2126 2126 modulus (by decide) (sixth_constant (by decide))

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.sixth_small_modulus
#print axioms Fleet687.Bonferroni.sixth_middle_modulus
#print axioms Fleet687.Bonferroni.sixth_high_modulus
#print axioms Fleet687.Bonferroni.sixth_small_margin
#print axioms Fleet687.Bonferroni.sixth_middle_margin
#print axioms Fleet687.Bonferroni.sixth_high_margin
