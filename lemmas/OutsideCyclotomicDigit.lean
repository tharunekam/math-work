import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand
import Mathlib.Data.Nat.Factorization.Induction
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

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

private def HasDigit (n : ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ ∃ c : ℤ, (c=1 ∨ c= -1) ∧
    ∃ u : ℤ[X], cyclotomic n ℤ = 1+X^h*(C c+X*u)

private theorem prime_step (n p : ℕ) (hp : p.Prime) (ih : HasDigit n) :
    HasDigit (n*p) := by
  obtain ⟨h, hh, c, hc, u, hu⟩ := ih
  have expid := congrArg (expand ℤ p) hu
  simp only [map_add, map_one, map_mul, map_pow, expand_X, expand_C, ← pow_mul] at expid
  by_cases hd : p ∣ n
  · rw [cyclotomic_expand_eq_cyclotomic hp hd] at expid
    refine ⟨p*h, Nat.mul_pos hp.pos hh, c, hc, X^(p-1) * expand ℤ p u, ?_⟩
    rw [expid]
    have hx : (X : ℤ[X])^p = X*X^(p-1) := by
      rw [← pow_succ', Nat.sub_add_cancel hp.pos]
    conv_lhs => arg 2; arg 2; arg 2; rw [hx]
    ring
  · rw [cyclotomic_expand_eq_cyclotomic_mul hp hd] at expid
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
    refine ⟨h, hh, -c, ?_, v, ?_⟩
    · rcases hc with h1 | h1 <;> simp [h1]
    · simpa only [map_neg] using hv

/-- A polynomial identity valid independently of the point of evaluation. -/
theorem polynomial_first_digit {d : ℕ} (hd : 0 < d) :
    ∃ h : ℕ, 0 < h ∧ ∃ c : ℤ, (c=1 ∨ c= -1) ∧
      ∃ u : ℤ[X], cyclotomic (2*d) ℤ = 1+X^h*(C c+X*u) := by
  change HasDigit (2*d)
  induction d using induction_on_primes with
  | zero => omega
  | one =>
    refine ⟨1, by decide, 1, Or.inl rfl, 0, ?_⟩
    simp [cyclotomic_two, add_comm]
  | prime_mul p d hp ih =>
    have hd' : 0 < d := Nat.pos_of_mul_pos_left hd
    simpa only [Nat.mul_left_comm, Nat.mul_comm, Nat.mul_assoc] using prime_step (2*d) p hp (ih hd')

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
#print axioms OutsideCyclotomicDigit.eval_first_digit
end OutsideCyclotomicDigit
