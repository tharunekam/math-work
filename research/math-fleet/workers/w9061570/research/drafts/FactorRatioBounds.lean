prelude
import FactorListBound
import SquareWidthObstruction

namespace OeisA67599Research

/-- A shift of at most six powers absorbs the decimal exponent width. -/
theorem exponent_width_after_small_power {p a E r : Nat}
    (hp : 2 ≤ p) (hr : r ≤ 6)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10 * a) :
    E ≤ 10 * p ^ (a - r) := by
  have hbase := exponent_width_after_six hp hsmall hwidth
  have hshift : a - 6 ≤ a - r := by omega
  exact Nat.le_trans hbase
    (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_right (by omega : 0 < p) hshift))

/-- The first encoded block has a sharper bound than a full place-value block. -/
theorem initial_block_ratio_bound {p a E r : Nat}
    (hp : 2 ≤ p) (hr : r ≤ 6) (ha : r ≤ a) (he : a < E)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10 * a) :
    (p * E + a + 1) * p ^ r ≤ 10 * (p + 1) * p ^ a := by
  have hcode : p * E + a + 1 ≤ (p + 1) * E := by
    rw [Nat.add_mul, Nat.one_mul]
    omega
  have hplace := exponent_width_after_small_power hp hr hsmall hwidth
  have hfirst := Nat.le_trans hcode (Nat.mul_le_mul_left (p + 1) hplace)
  have hscaled := Nat.mul_le_mul_right (p ^ r) hfirst
  have hpower : p ^ (a - r) * p ^ r = p ^ a := by
    rw [← Nat.pow_add, show a - r + r = a by omega]
  calc
    (p * E + a + 1) * p ^ r ≤ ((p + 1) * (10 * p ^ (a - r))) * p ^ r := hscaled
    _ = 10 * (p + 1) * (p ^ (a - r) * p ^ r) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    _ = 10 * (p + 1) * p ^ a := by rw [hpower]

/-- The exact leading-prime-two bound for every repeated exponent. -/
theorem initial_two_square_gain {a E : Nat} (ha : 2 ≤ a)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10 * a) :
    (2 * E + a + 1) * 4 ≤ 23 * 2 ^ a := by
  have h := factor_exponent_replacement
    (p := 2) (a := a) (E := E) (A := 2) (S := 1) (B := 1)
    (by decide) ha hsmall hwidth
  simpa only [Nat.mul_one] using h

/-- The initial prime-two ratio is at most three in a cube-full integer. -/
theorem initial_two_cubefull_gain {a E : Nat} (ha : 3 ≤ a) (he : a < E)
    (hsmall : a < 10 → E ≤ 10) (hwidth : E ≤ 10 * a) :
    2 * E + a + 1 ≤ 3 * 2 ^ a := by
  by_cases hthree : a = 3
  · subst a
    have h := hsmall (by decide)
    change 2 * E + 4 ≤ 24
    omega
  by_cases hfour : a = 4
  · subst a
    have h := hsmall (by decide)
    change 2 * E + 5 ≤ 48
    omega
  by_cases hfive : a = 5
  · subst a
    have h := hsmall (by decide)
    change 2 * E + 6 ≤ 96
    omega
  have h := initial_block_ratio_bound (p := 2) (r := 6)
    (by decide) (by decide) (by omega) he hsmall hwidth
  change (2 * E + a + 1) * 64 ≤ 30 * 2 ^ a at h
  omega

/-- Every later cube-full block with prime at least five is nonincreasing. -/
theorem cubefull_block_width (b : FactorBlock)
    (hp : 5 ≤ b.prime) (ha : 3 ≤ b.exponent)
    (hsmallPrime : b.prime < 10 → b.primeWidth ≤ 10)
    (hprimeWidth : b.primeWidth ≤ 10 * b.prime)
    (hsmallExponent : b.exponent < 10 → b.exponentWidth ≤ 10)
    (hexponentWidth : b.exponentWidth ≤ 10 * b.exponent) :
    b.primeWidth * b.exponentWidth ≤ b.prime ^ b.exponent := by
  have hbase : 10 * b.primeWidth ≤ b.prime ^ 3 := by
    by_cases hsmall : b.prime < 10
    · have hw := hsmallPrime hsmall
      have hpower := Nat.pow_le_pow_left hp 3
      change 125 ≤ b.prime ^ 3 at hpower
      omega
    · have hp10 : 10 ≤ b.prime := by omega
      have hpower := Nat.pow_le_pow_left hp10 2
      have hscaled := Nat.mul_le_mul_right b.prime hpower
      change 100 * b.prime ≤ b.prime ^ 3 at hscaled
      omega
  have hwidth := exponent_width_after_small_power
    (p := b.prime) (r := 3) (by omega) (by decide)
    hsmallExponent hexponentWidth
  have hfirst := Nat.mul_le_mul_left b.primeWidth hwidth
  have hsecond := Nat.mul_le_mul_right (b.prime ^ (b.exponent - 3)) hbase
  calc
    b.primeWidth * b.exponentWidth ≤
        (10 * b.primeWidth) * b.prime ^ (b.exponent - 3) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hfirst
    _ ≤ b.prime ^ 3 * b.prime ^ (b.exponent - 3) := hsecond
    _ = b.prime ^ b.exponent := by
      rw [← Nat.pow_add, show 3 + (b.exponent - 3) = b.exponent by omega]

/-- The first odd prime at least five already has ratio at most four fifths. -/
theorem cubefull_initial_large_coefficient {p : Nat} (hp : 5 ≤ p) :
    50 * (p + 1) ≤ 4 * p ^ 3 := by
  have hpower := Nat.pow_le_pow_left hp 2
  have hscaled := Nat.mul_le_mul_right (4 * p) hpower
  calc
    50 * (p + 1) ≤ 100 * p := by omega
    _ = 25 * (4 * p) := by omega
    _ ≤ p ^ 2 * (4 * p) := hscaled
    _ = 4 * p ^ 3 := by
      simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
        Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]

end OeisA67599Research
