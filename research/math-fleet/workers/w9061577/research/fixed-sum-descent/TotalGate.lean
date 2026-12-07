import Mathlib
namespace W9061577.TotalGate

theorem quarter (T a b N : ℤ) (ha : 0 < a) (hab : a ≤ b) (ht : 0 < T)
    (hN : 2*N < T^3) (hp : 24*a*b*(T+a+b) ≤ T^3+N) : 4*a ≤ T := by
  by_contra! hh
  have h₁ : 0 ≤ a*(b-a)*T := mul_nonneg (mul_nonneg ha.le (by omega)) ht.le
  have h₂ : 0 ≤ a*b*(a+b) := mul_nonneg (mul_nonneg ha.le (by omega)) (by omega)
  have h₃ : 0 < (4*a-T)*(4*a+T)*T := mul_pos (mul_pos (by omega) (by omega)) ht
  nlinarith only [hN,hp,h₁,h₂,h₃]

theorem modulus_cap (T a b N B H Y : ℤ) (ha : 0 < a) (hab : a ≤ b)
    (ht : 0 < T) (htB : T ≤ B) (hN : 2*N < T^3) (hH : 3*B < 2*H)
    (hY : Y=T+2*(a+b)) (high : H < Y)
    (hp : 24*a*b*(T+a+b) ≤ T^3+N) :
    3*a*H*(2*H-3*B) < B^3+N := by
  have hq := quarter T a b N ha hab ht hN hp
  have hA : 0 < H := by omega
  have h₁ : H ≤ Y+T := by omega
  have h₂ : 2*H-3*B < 2*(Y-T-2*a) := by omega
  have hp₁ := mul_lt_mul_of_pos_left h₂ hA
  have hp₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ 2*(Y-T-2*a) by omega)
  have hp₃ := mul_lt_mul_of_pos_left (lt_of_lt_of_le hp₁ hp₂) (show 0 < 3*a by omega)
  have hid : 3*a*((Y+T)*(2*(Y-T-2*a))) = 24*a*b*(T+a+b) := by rw [hY]; ring
  rw [hid] at hp₃
  have hT3 : T^3 ≤ B^3 := by gcongr
  nlinarith only [hp₃,hp,hT3]

theorem cubic_window (T a b N X R : ℤ) (hx : X=T+2*a) (hr : R=T+a+2*b)
    (hn : (T+2*a)^3+(T+2*b)^3-(T+2*(a+b))^3-T = N) :
    X^3-X = 2*a*(a^2-1)+N+6*a*R^2 := by
  subst X R
  linear_combination hn
end W9061577.TotalGate
