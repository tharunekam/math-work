import Mathlib

namespace W13GrowingAlphabet

theorem large_prime_exp_square (p : ℕ) (hp : 5 ≤ p) (e : ℕ) :
    (e+1)^2 ≤ p^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [pow_succ p e]
    calc
      (e+1+1)^2 ≤ 4*(e+1)^2 := by nlinarith
      _ ≤ 4*p^e := Nat.mul_le_mul_left 4 ih
      _ ≤ p^e*p := by
        rw [Nat.mul_comm 4]
        exact Nat.mul_le_mul_left _ (by omega)

theorem three_exp_square (e : ℕ) : (e+1)^2 ≤ 2*3^e := by
  induction e with
  | zero => decide
  | succ e ih =>
    by_cases he : e=0
    · subst e; decide
    · have he1 : 1 ≤ e := by omega
      rw [pow_succ (3 : ℕ) e]
      calc
        (e+1+1)^2 ≤ 3*(e+1)^2 := by nlinarith [he1]
        _ ≤ 3*(2*3^e) := Nat.mul_le_mul_left 3 ih
        _ = 2*(3^e*3) := by ring

theorem exceptional_exp_square {e B a v p : ℕ}
    (he : e ≤ B) (hdepth : (B+1)^2 ≤ p^a) (hav : a ≤ v)
    (hp : 0 < p) : (e+1)^2 ≤ p^v := by
  calc
    (e+1)^2 ≤ (B+1)^2 := Nat.pow_le_pow_left (by omega) _
    _ ≤ p^a := hdepth
    _ ≤ p^v := Nat.pow_le_pow_right hp hav

/-- A generic finite large-shift interface, independent of prime distribution. -/
theorem squared_budget {E O B j : ℕ}
    (hE : E ≤ B+1) (hO : O^2 ≤ 2*j)
    (hj : 8*(B+1)^2 ≤ j) : 2*E*O ≤ j := by
  have hEs : E^2 ≤ (B+1)^2 := Nat.pow_le_pow_left hE _
  have hm := Nat.mul_le_mul hEs hO
  have h4 := Nat.mul_le_mul_left 4 hm
  have hlast := Nat.mul_le_mul_right j hj
  have hs : (2*E*O)^2 ≤ j^2 := by nlinarith only [h4, hlast]
  by_contra! hb
  have hx : j+1 ≤ 2*E*O := by omega
  have hsq : (j+1)^2 ≤ (2*E*O)^2 := Nat.pow_le_pow_left hx _
  have hj0 : 0 ≤ j := Nat.zero_le _
  nlinarith only [hs, hsq, hj0]

#print axioms large_prime_exp_square
#print axioms three_exp_square
#print axioms exceptional_exp_square
#print axioms squared_budget
end W13GrowingAlphabet
