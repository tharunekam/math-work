import Mathlib

namespace Fleet687.Bonferroni

set_option maxRecDepth 10000

theorem fractional_modulus_degree (x B C D : ℕ) (hx : 0<x)
    (scale : B^1024 ≤ (2*x)^1025)
    (modulus : D^65536 ≤ (2*C*x)^65536*B^171352) :
    D^8 ≤ (16*C)^8*x^29 := by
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
  have enough : E*8≤29*N := by decide
  have eight : D^(8*N) ≤ C^(8*N)*y^(29*N) := by
    calc
      D^(8*N) = (D^N)^8 := by rw [←pow_mul,Nat.mul_comm N 8]
      _ ≤ (C^N*y^E)^8 := Nat.pow_le_pow_left scaled 8
      _ = C^(8*N)*y^(E*8) := by rw [mul_pow,←pow_mul,←pow_mul,Nat.mul_comm N 8]
      _ ≤ C^(8*N)*y^(29*N) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right yp enough)
  have root : D^8≤C^8*y^29 := by
    by_contra! weak
    have greater := Nat.pow_lt_pow_left weak (by decide : 0<N)
    rw [mul_pow,←pow_mul,←pow_mul,←pow_mul] at greater
    exact (not_lt_of_ge eight) greater
  change D^8≤C^8*(2*x)^29 at root
  calc D^8 ≤ C^8*(2*x)^29 := root
       _ = (2^29*C^8)*x^29 := by rw [mul_pow]; ac_rfl
       _ ≤ (16^8*C^8)*x^29 :=
         Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide : (2:ℕ)^29≤16^8))
       _ = (16*C)^8*x^29 := by rw [mul_pow]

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
