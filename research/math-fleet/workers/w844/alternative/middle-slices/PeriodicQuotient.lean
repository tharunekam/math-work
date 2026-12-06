import Mathlib

/-!
# Exact integer quotient for the finite periodic sieve mask

The donor builds a bit at every multiple of p by adjoining a shifted copy at
each step. Multiplying by 2^p - 1 telescopes this polynomial. The argument
takes the donor recurrence as a hypothesis so its definitions can be reused.
-/
namespace W844.PeriodicQuotient

def quotient (p d : ℕ) : ℕ := (2 ^ (p * 2^d) - 1) / (2^p - 1)

theorem product (p : ℕ) (hp : 0 < p) (mask : ℕ → ℕ) (zero : mask 0 = 1)
    (step : ∀ d, mask (d+1) = mask d ||| (mask d <<< (p*2^d))) (d : ℕ) :
    mask d * (2^p - 1) + 1 = 2^(p*2^d) := by
  have base : 1 < (2:ℕ)^p := Nat.one_lt_two_pow (by omega)
  induction d with
  | zero =>
    rw [zero]
    simp only [pow_zero, Nat.mul_one, Nat.one_mul]
    omega
  | succ d ih =>
    have small : mask d < 2^(p*2^d) := by
      have h := Nat.le_mul_of_pos_right (mask d) (by omega : 0 < 2^p - 1)
      omega
    have exponent : (2:ℕ)^(p*2^(d+1)) = 2^(p*2^d) * 2^(p*2^d) := by
      rw [pow_succ (2:ℕ) d, show p*(2^d*2) = p*2^d+p*2^d by ring, pow_add]
    rw [step d, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt small (mask d),
      Nat.shiftLeft_eq, exponent, ← ih]
    ring

theorem quotient_eq (p : ℕ) (hp : 0 < p) (mask : ℕ → ℕ) (zero : mask 0 = 1)
    (step : ∀ d, mask (d+1) = mask d ||| (mask d <<< (p*2^d))) (d : ℕ) :
    quotient p d = mask d := by
  have eqn := product p hp mask zero step d
  have base : 1 < (2:ℕ)^p := Nat.one_lt_two_pow (by omega)
  unfold quotient
  apply Nat.div_eq_of_eq_mul_left (by omega)
  omega

def doubling (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | d+1 => let v := doubling p d
           v ||| (v <<< (p*2^d))

theorem doubling_eq (p d : ℕ) (hp : 0 < p) : quotient p d = doubling p d :=
  quotient_eq p hp (doubling p) rfl (fun _ => rfl) d

theorem prime_seventeen : quotient 17 12 = doubling 17 12 := doubling_eq 17 12 (by decide)
theorem prime_1811 : quotient 1811 6 = doubling 1811 6 := doubling_eq 1811 6 (by decide)
theorem prime_2339 : quotient 2339 7 = doubling 2339 7 := doubling_eq 2339 7 (by decide)

#print axioms product
#print axioms quotient_eq
#print axioms doubling_eq

end W844.PeriodicQuotient
