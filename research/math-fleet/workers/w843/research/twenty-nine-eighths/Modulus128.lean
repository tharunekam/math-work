import Mathlib

namespace Fleet687.Bonferroni

set_option maxRecDepth 10000

theorem band_modulus_128 (x B C D : ℕ) (hx : 0<x)
    (scale : B^1024 ≤ (2*x)^1025)
    (modulus : D^65536 ≤ (2*C*x)^65536*B^171352) :
    D^128 ≤ (16*C)^128*x^463 := by
  let N : ℕ := 65536*1024
  let E : ℕ := N+1025*171352
  let y := 2*x
  have yp : 0<y := by dsimp only [y]; omega
  have pc : 2*C*x=C*y := by dsimp only [y]; ring
  have scaled : D^N ≤ C^N*y^E := by
    calc
      D^N = (D^65536)^1024 := pow_mul .. 
      _ ≤ ((2*C*x)^65536*B^171352)^1024 := Nat.pow_le_pow_left modulus 1024
      _ = (C*y)^N*(B^1024)^171352 := by
        rw [pc,mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_comm 171352 1024]
      _ ≤ (C*y)^N*(y^1025)^171352 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left scale 171352)
      _ = C^N*y^E := by rw [mul_pow,←pow_mul,show E=N+1025*171352 from rfl,pow_add]; ac_rfl
  have enough : E*128≤463*N := by decide
  have powered : D^(128*N) ≤ C^(128*N)*y^(463*N) := by
    calc
      D^(128*N) = (D^N)^128 := by rw [←pow_mul,Nat.mul_comm N 128]
      _ ≤ (C^N*y^E)^128 := Nat.pow_le_pow_left scaled 128
      _ = C^(128*N)*y^(E*128) := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm N 128]
      _ ≤ C^(128*N)*y^(463*N) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right yp enough)
  have root : D^128≤C^128*y^463 := by
    by_contra! weak
    have greater := Nat.pow_lt_pow_left weak (by decide : 0<N)
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at greater
    exact (not_lt_of_ge powered) greater
  change D^128≤C^128*(2*x)^463 at root
  calc D^128 ≤ C^128*(2*x)^463 := root
       _ = (2^463*C^128)*x^463 := by rw [mul_pow]; ac_rfl
       _ ≤ (16^128*C^128)*x^463 :=
         Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^463≤16^128))
       _ = (16*C)^128*x^463 := by rw [mul_pow]

/-- With this modulus bound and the 128th-power prime density the survivor interval fits x^(29/8). -/
theorem band_window_margin_128 {x q H D K : ℝ} (hx : 0 < x) (hq : 0 ≤ q)
    (hH : 0 ≤ H) (hK : 0 ≤ K)
    (density : 1 ≤ x*q^128) (modulus : D^128 ≤ K^128*x^463)
    (large : (512*K)^8*x^29 < H^8) : D < H*q/512 := by
  by_contra! weak
  have bad : H*q ≤ 512*D := by linarith only [weak]
  have upper := pow_le_pow_left₀ (mul_nonneg hH hq) bad 128
  have raised := pow_lt_pow_left₀ large (by positivity : 0 ≤ (512*K)^8*x^29) (by decide : 16 ≠ 0)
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
