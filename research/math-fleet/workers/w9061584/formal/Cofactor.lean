import Tail
import Mathlib

namespace W9061584.Cofactor

open W9061584.Tail

/-- Divisor sum and value determine the base of a nontrivial prime power. -/
theorem recover_base (p : ℤ) (e : ℕ) :
    p*(geometric p (e+1)-p^(e+1)) = geometric p (e+1)-1 := by
  calc p*(geometric p (e+1)-p^(e+1)) = p*geometric p e := by
         rw [geometric_succ]; ring
       _ = geometric p (e+1)-1 := by change _ = p*geometric p e+1-1; ring

/-- For two distinct first powers, the sum of the primes is σ(R)−R−1. -/
theorem squarefree_pair {p q R T : ℤ} (hr : R=p*q) (ht : T=(p+1)*(q+1)) :
    (T-R-1)^2 - 4*R = (q-p)^2 := by
  rw [hr,ht];ring

/-- With two primes and one repeated exponent, the smaller prime is at most the cube root. -/
theorem repeated_pair_cube {p q e f : ℕ} (hp : 1 ≤ p) (hpq : p ≤ q)
    (he : 1 ≤ e) (hf : 1 ≤ f) (hrepeated : 2 ≤ e ∨ 2 ≤ f) :
    p^3 ≤ p^e*q^f := by
  have pe : p ≤ p^e := Nat.le_self_pow (by omega) p
  have qf : q ≤ q^f := Nat.le_self_pow (by omega) q
  rcases hrepeated with h|h
  · calc p^3 = p^2*p := by ring
         _ ≤ p^e*q^f := Nat.mul_le_mul (by gcongr) (hpq.trans qf)
  · calc p^3 = p*p^2 := by ring
         _ ≤ p^e*q^f := Nat.mul_le_mul pe (by calc p^2 ≤ q^2 := by gcongr
                                                    _ ≤ q^f := by gcongr; omega)

/-- Any three ordered nontrivial factors force the same cube-root bound. -/
theorem triple_cube {p x y z r : ℕ} (hx : p ≤ x) (hy : p ≤ y) (hz : p ≤ z) (hr : 1 ≤ r) :
    p^3 ≤ x*y*z*r := by
  calc p^3 = p*p*p*1 := by ring
       _ ≤ x*y*z*r := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hx hy) hz) hr

end W9061584.Cofactor
