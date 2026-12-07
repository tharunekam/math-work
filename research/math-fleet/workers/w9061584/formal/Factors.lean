import Tail
import Mathlib

namespace W9061584.Factors

open Finset ArithmeticFunction
open W9061584.Tail

/-- Compare the executable geometric sum with Mathlib divisor sums. -/
theorem geometric_cast_sigma {p : ℕ} (hp : p.Prime) (e : ℕ) :
    geometric (p : ℤ) e = ((sigma 1 (p^e) : ℕ) : ℤ) := by
  induction e with
  | zero => simp [geometric]
  | succ e ih =>
    have hrec : sigma 1 (p^(e+1)) = sigma 1 (p^e)*p+1 := by
      rw [sigma_one_apply_prime_pow hp, sigma_one_apply_prime_pow hp,
        Finset.sum_range_succ', pow_zero, Finset.sum_mul]
      simp_rw [pow_succ]
    rw [geometric, ih, hrec]
    push_cast
    ring

/-- If a coprime prefix divides the original integer, the gcd divides its excess. -/
theorem prefix_gcd {a r E : ℕ} (hc : a.Coprime r)
    (h : sigma 1 (a*r) = 2*(a*r)+E) : Nat.gcd (sigma 1 a) (2*a) ∣ E := by
  rw [isMultiplicative_sigma.map_mul_of_coprime hc] at h
  have hS := dvd_mul_of_dvd_left (Nat.gcd_dvd_left (sigma 1 a) (2*a)) (sigma 1 r)
  rw [h] at hS
  have hA : Nat.gcd (sigma 1 a) (2*a) ∣ 2*(a*r) := by
    rw [← Nat.mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right (sigma 1 a) (2*a)) r
  exact (Nat.dvd_add_right hA).mp hS

/-- A computed Bézout coefficient certifies a candidate cofactor residue. -/
theorem cofactor_residue {S A R T E g m a e u v : ℤ}
    (hs : S=g*m) (ha : A=g*a) (he : E=g*e) (hg : g≠0)
    (hz : u*a+v*m=1) (h : S*T=A*R+E) : m ∣ R+u*e := by
  have hh : m*T=a*R+e := by
    apply mul_left_cancel₀ hg
    linear_combination h - T*hs + R*ha + he
  refine ⟨u*T+v*R, ?_⟩
  linear_combination -R*hz - u*hh

/-- Reduction of the exponent-at-least-two interval to an actual coprime factorization. -/
theorem terminal_power {a p e E : ℕ} (hp : p.Prime)
    (hc : a.Coprime p) (hE : E < sigma 1 a)
    (h : sigma 1 (a * p^(e+2)) = 2*(a*p^(e+2))+E) :
    let S : ℤ := ((sigma 1 a : ℕ) : ℤ)
    let D := 2*(a : ℤ)-S
    S < D*(p : ℤ) ∧ D*((p : ℤ)-1) < S := by
  dsimp only
  apply one_prime_power e (by exact_mod_cast hp.one_lt) (E := (E : ℤ)) (by positivity)
      (by exact_mod_cast hE)
  rw [geometric_cast_sigma hp]
  rw [isMultiplicative_sigma.map_mul_of_coprime (hc.pow_right _)] at h
  have hh := congrArg (Nat.cast : ℕ → ℤ) h
  push_cast at hh
  linear_combination hh

end W9061584.Factors
