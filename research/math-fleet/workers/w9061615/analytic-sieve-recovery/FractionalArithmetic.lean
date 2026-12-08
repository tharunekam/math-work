import SieveModulusScale

namespace Fleet687.Bonferroni

set_option maxRecDepth 10000

theorem fractional_modulus_degree (x B C D : ℕ) (hx : 0<x)
    (scale : B^1024 ≤ (2*x)^1025)
    (modulus : D^65536 ≤ (2*C*x)^65536*B^171352) :
    D^8 ≤ (16*C)^8*x^29 := by
  exact sieve_modulus_scale (s := 1024) (t := 1025) (m := 65536) (v := 171352)
    (k := 8) (e := 29) hx (by decide) scale modulus
    (by decide) (by decide)

theorem fractional_window_margin {H x K q D : ℝ}
    (hx : 0≤x) (hq : 0≤q) (hH : 0≤H) (hD : 0≤D)
    (density : 1≤x*q^32) (modulus : D^8≤K^8*x^29)
    (long : (512*K)^32*x^117 < H^32) :
    D < H*q/512 := by
  by_contra! weak
  have bad : H*q≤512*D := by linarith only [weak]
  have high := pow_le_pow_left₀ (mul_nonneg hH hq) bad 32
  have d := pow_le_pow_left₀ (pow_nonneg hD 8) modulus 4
  have cross : H^32≤(512*K)^32*x^117 := by
    calc H^32 = H^32*1 := (mul_one _).symm
         _ ≤ H^32*(x*q^32) := mul_le_mul_of_nonneg_left density (pow_nonneg hH _)
         _ = x*(H*q)^32 := by ring
         _ ≤ x*(512*D)^32 := mul_le_mul_of_nonneg_left high hx
         _ = (x*512^32)*(D^8)^4 := by ring
         _ ≤ (x*512^32)*(K^8*x^29)^4 := mul_le_mul_of_nonneg_left d (by positivity)
         _ = (512*K)^32*x^117 := by ring
  exact (not_lt_of_ge cross) long

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.fractional_modulus_degree
#print axioms Fleet687.Bonferroni.fractional_window_margin
