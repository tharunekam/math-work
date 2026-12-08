import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-! The first nonconstant coefficient of every even cyclotomic polynomial is a unit.
The proof uses the two cyclotomic prime-expansion identities. -/
namespace OutsideCyclotomicDigit

open Polynomial

private theorem quotient_digit {R : Type*} [CommRing R] (x a c u v y q : R)
    (ha : a = x*q) (he : y*(1+a*(c+x*u)) = 1+a*x*v) :
    ∃ w : R, y = 1+a*(-c+x*w) := by
  let D := x*v - y*(c+x*u)
  have hD : y = 1+a*D := by
    dsimp [D]
    linear_combination he
  refine ⟨v-y*u-c*q*D, ?_⟩
  calc
    y = 1+a*D := hD
    _ = 1+a*(-c+x*(v-y*u-c*q*D)) := by
      conv_lhs => arg 2; arg 2; change x*v - y*(c+x*u)
      linear_combination -a*c*(hD.trans (by rw [ha]))

private def HasDigit (n h : ℕ) : Prop :=
  0 < h ∧ ∃ c : ℤ, (c=1 ∨ c= -1) ∧
    ∃ u : ℤ[X], cyclotomic n ℤ = 1+X^h*(C c+X*u)

private theorem prime_step (n p h : ℕ) (hp : p.Prime) (ih : HasDigit n h) :
    HasDigit (n*p) (if p ∣ n then p*h else h) := by
  obtain ⟨hh, c, hc, u, hu⟩ := ih
  have expid := congrArg (expand ℤ p) hu
  simp only [map_add, map_one, map_mul, map_pow, expand_X, expand_C, ← pow_mul] at expid
  by_cases hd : p ∣ n
  · rw [if_pos hd]
    rw [cyclotomic_expand_eq_cyclotomic hp hd] at expid
    refine ⟨Nat.mul_pos hp.pos hh, c, hc, X^(p-1) * expand ℤ p u, ?_⟩
    rw [expid]
    have hx : (X : ℤ[X])^p = X*X^(p-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    conv_lhs => arg 2; arg 2; arg 2; rw [hx]
    ring
  · rw [if_neg hd]
    rw [cyclotomic_expand_eq_cyclotomic_mul hp hd] at expid
    rw [hu] at expid
    have hpow : h+1 ≤ p*h := by
      have := Nat.mul_le_mul_right h hp.two_le
      omega
    have hX : (X : ℤ[X])^(p*h) = X^h*X*X^(p*h-(h+1)) := by
      rw [← pow_succ, ← pow_add, Nat.add_sub_of_le hpow]
    have hXh : (X : ℤ[X])^h = X*X^(h-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hh]
    have he : cyclotomic (n*p) ℤ * (1+X^h*(C c+X*u)) =
        1+X^h*X*(X^(p*h-(h+1))*(C c+X^p*expand ℤ p u)) := by
      rw [expid, hX]; ring
    obtain ⟨v,hv⟩ := quotient_digit X (X^h) (C c) u _ _ (X^(h-1)) hXh he
    refine ⟨hh, -c, ?_, v, ?_⟩
    · rcases hc with h1 | h1 <;> simp [h1]
    · simpa only [map_neg] using hv

open UniqueFactorizationMonoid

private theorem radical_mul_prime {n p : ℕ} (hn : 0<n) (hp : p.Prime) :
    radical (n*p) = if p ∣ n then radical n else p * radical n := by
  simp only [Nat.radical_eq_prod_primeFactors, Nat.primeFactors_mul hn.ne' hp.ne_zero,
    hp.primeFactors, Finset.union_singleton]
  by_cases h : p ∣ n
  · have hm := Nat.mem_primeFactors.mpr ⟨hp,h,hn.ne'⟩
    simp [h,Finset.insert_eq_of_mem hm]
  · have hm : p ∉ n.primeFactors := fun hmem => h (Nat.dvd_of_mem_primeFactors hmem)
    simp [h,Finset.prod_insert hm]

private theorem exists_radical_digit {d : ℕ} (hd : 0 < d) :
    ∃ h, HasDigit (2*d) h ∧ h*radical (2*d)=2*d := by
  induction d using induction_on_primes with
  | zero => omega
  | one =>
    refine ⟨1, ⟨by decide, 1, Or.inl rfl, 0, ?_⟩, ?_⟩
    · simp [cyclotomic_two, add_comm]
    · simp [Nat.radical_eq_prod_primeFactors, Nat.prime_two.primeFactors]
  | prime_mul p d hp ih =>
    have hd' : 0 < d := Nat.pos_of_mul_pos_left hd
    obtain ⟨h,hc,hh⟩ := ih hd'
    rw [show 2*(p*d)=(2*d)*p by ring]
    refine ⟨_, prime_step (2*d) p h hp hc, ?_⟩
    rw [radical_mul_prime (show 0<2*d by omega) hp]
    split_ifs <;> calc
      _ = (h*radical (2*d))*p := by ring
      _ = (2*d)*p := by rw [hh]

/-- A uniform polynomial identity at positive even index. -/
theorem polynomial_first_digit {d : ℕ} (hd : 0 < d) :
    ∃ h : ℕ, 0 < h ∧ ∃ c : ℤ, (c=1 ∨ c= -1) ∧
      ∃ u : ℤ[X], cyclotomic (2*d) ℤ = 1+X^h*(C c+X*u) := by
  obtain ⟨h,hc,_⟩ := exists_radical_digit hd
  exact ⟨h,hc⟩

/-- At odd d the first degree is exactly d divided by the product of
its distinct prime factors. The displayed factorization determines all
coefficients up to and including that degree. -/
theorem radical_first_digit {d : ℕ} (hd : Odd d) :
    0 < d / radical d ∧ ∃ c : ℤ, (c=1 ∨ c= -1) ∧
      ∃ u : ℤ[X], cyclotomic (2*d) ℤ = 1+X^(d / radical d)*(C c+X*u) := by
  have hpos : 0 < d := by obtain ⟨j,hj⟩ := hd; omega
  have htwo : ¬ 2 ∣ d := by obtain ⟨j,hj⟩ := hd; omega
  obtain ⟨h,hc,hh⟩ := exists_radical_digit hpos
  have hr : radical (2*d) = 2*radical d := by
    rw [Nat.mul_comm, radical_mul_prime hpos Nat.prime_two, if_neg htwo]
  rw [hr] at hh
  have hsmall : h*radical d = d := by nlinarith only [hh]
  have hh' : d/radical d = h := calc
    d/radical d = (h*radical d)/radical d := congrArg (· / radical d) hsmall.symm
    _ = h := Nat.mul_div_cancel h (Nat.radical_pos d)
  simpa only [hh', HasDigit] using hc

/-- The constant coefficient, every intervening zero, and the first unit coefficient. -/
theorem first_coefficients {d : ℕ} (hd : Odd d) :
    (cyclotomic (2*d) ℤ).coeff 0 = 1 ∧
    (∀ j, 0 < j → j < d / radical d → (cyclotomic (2*d) ℤ).coeff j = 0) ∧
    ((cyclotomic (2*d) ℤ).coeff (d / radical d) = 1 ∨
      (cyclotomic (2*d) ℤ).coeff (d / radical d) = -1) := by
  obtain ⟨hh,c,hc,u,hu⟩ := radical_first_digit hd
  rw [hu]
  constructor
  · simp [Ne.symm hh.ne']
  constructor
  · intro j hj hlow
    simp [coeff_X_pow_mul', not_le_of_gt hlow, coeff_one, hj.ne']
  · simpa [coeff_X_pow_mul', coeff_one, hh.ne'] using hc

/-- Evaluating at an arbitrary integer power gives the form used by the
unique-least-exponent obstruction for products of 2p^j-1. -/
theorem eval_first_digit {d e : ℕ} (hd : 0 < d) (he : 0 < e) (p : ℤ) :
    ∃ b : ℕ, 0 < b ∧ ∃ c v : ℤ, (c=1 ∨ c= -1) ∧
      (cyclotomic (2*d) ℤ).eval (p^e) = 1+p^b*(c+p*v) := by
  obtain ⟨h,hh,c,hc,u,hu⟩ := polynomial_first_digit hd
  refine ⟨e*h, Nat.mul_pos he hh, c, p^(e-1)*u.eval (p^e), hc, ?_⟩
  have hp : p^e = p*p^(e-1) := by rw [← pow_succ', Nat.sub_add_cancel he]
  rw [hu]
  simp only [eval_add,eval_one,eval_mul,eval_pow,eval_X,eval_C,← pow_mul]
  simp only [hp, mul_assoc]

#print axioms OutsideCyclotomicDigit.polynomial_first_digit
#print axioms OutsideCyclotomicDigit.first_coefficients
#print axioms OutsideCyclotomicDigit.radical_first_digit
#print axioms OutsideCyclotomicDigit.eval_first_digit
end OutsideCyclotomicDigit
