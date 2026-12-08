import SieveModulusScale

namespace Fleet687.Bonferroni

set_option maxRecDepth 10000

theorem band_modulus_128 (x B C D : ℕ) (hx : 0<x)
    (scale : B^1024 ≤ (2*x)^1025)
    (modulus : D^65536 ≤ (2*C*x)^65536*B^171352) :
    D^128 ≤ (16*C)^128*x^463 := by
  exact sieve_modulus_scale (s := 1024) (t := 1025) (m := 65536) (v := 171352)
    (k := 128) (e := 463) hx (by decide) scale modulus
    (by decide) (by decide)

/-- With this modulus bound and the 128th-power prime density the survivor interval fits x^(29/8). -/
theorem band_window_margin_128 {x q H D K : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (density : 1 ≤ x*q^128) (modulus : D^128 ≤ K^128*x^463)
    (large : (512*K)^8*x^29 < H^8) : D < H*q/512 := by
  by_contra! weak
  have bad : H*q ≤ 512*D := by linarith only [weak]
  have upper := pow_le_pow_left₀ (mul_nonneg hH hq) bad 128
  have raised := pow_lt_pow_left₀ large (mul_nonneg (pow_nonneg (mul_nonneg (by norm_num) hK) 8) (pow_nonneg hx.le 29)) (by decide : 16 ≠ 0)
  rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul] at raised
  rw [mul_pow, mul_pow] at upper
  have low : H^128 ≤ x*(H^128*q^128) := by
    have := mul_le_mul_of_nonneg_left density (pow_nonneg hH 128)
    nlinarith only [this,show H^128*(x*q^128)=x*(H^128*q^128) by ring]
  have top : x*((512:ℝ)^128*D^128) ≤ (512*K)^128*x^464 := by
    calc
      _ ≤ x*((512:ℝ)^128*(K^128*x^463)) := by gcongr
      _ = _ := by rw [mul_pow,show (464:ℕ)=463+1 by decide,pow_succ]; ring
  exact (not_lt_of_ge (low.trans ((mul_le_mul_of_nonneg_left upper hx.le).trans top))) raised

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.band_modulus_128
#print axioms Fleet687.Bonferroni.band_window_margin_128
