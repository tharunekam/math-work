import SymbolicPairs

namespace E1052.BinaryHensel

/-- A geometric-series step lifts an odd integer's inverse by one binary digit. -/
theorem odd_inverse_two_pow {a : ℤ} (ha : Odd a) (n : ℕ) :
    ∃ u t : ℤ, a*u = 1+(2:ℤ)^n*t := by
  obtain ⟨s, hs⟩ := ha
  induction n with
  | zero => exact ⟨0, -1, by norm_num⟩
  | succ n ih =>
    obtain ⟨u,t,hu⟩ := ih
    refine ⟨1-2*s*u, -s*t, ?_⟩
    calc
      a*(1-2*s*u) = a-2*s*(a*u) := by ring
      _ = 1+(2:ℤ)^(n+1)*(-s*t) := by rw [hu, hs, pow_succ]; ring

/-- An odd multiplier can be cancelled in a divisibility condition modulo any power of two. -/
theorem cancel_odd_mod_two_pow (n : ℕ) {z a : ℤ} (ha : Odd a)
    (h : (2:ℤ)^n ∣ z*a) : (2:ℤ)^n ∣ z := by
  obtain ⟨u,t,hu⟩ := odd_inverse_two_pow ha n
  obtain ⟨k,hk⟩ := h
  refine ⟨k*u-z*t, ?_⟩
  calc
    z = z*(a*u-(2:ℤ)^n*t) := by rw [hu]; ring
    _ = (z*a)*u-(2:ℤ)^n*(z*t) := by ring
    _ = (2:ℤ)^n*(k*u-z*t) := by rw [hk]; ring

/-- A quadratic with odd linear coefficient and even quadratic coefficient
is injective modulo every power of two. This is the uniqueness used in the paired-word sieve. -/
theorem binary_quadratic_injective (n : ℕ) {b c x y : ℤ} (hb : Odd b) (hc : Even c)
    (h : (2:ℤ)^n ∣ (b*x+c*x^2)-(b*y+c*y^2)) : (2:ℤ)^n ∣ x-y := by
  rw [E1052.SymbolicPairs.quadratic_difference] at h
  exact cancel_odd_mod_two_pow n (E1052.SymbolicPairs.odd_difference_quotient hb hc) h

end E1052.BinaryHensel
