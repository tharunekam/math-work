import Mathlib

namespace A154258.FrobeniusOrbits

open Polynomial

noncomputable def orbitPolynomial {K : Type*} [Field K] (b : K) (N : ℕ) (S : Finset ℕ) : K[X] :=
  ∏ j ∈ S, (X - C (b^(N^j)))

theorem orbit_root_iff {K : Type*} [Field K] (b z : K) (N : ℕ) (S : Finset ℕ) :
    (orbitPolynomial b N S).eval z = 0 ↔ ∃ j ∈ S, z = b^(N^j) := by
  simp [orbitPolynomial, Polynomial.eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem scalar_orbit_congruence {K : Type*} [Field K] (b : K) (N p : ℕ) (S : Finset ℕ)
    (contains_zero : 0 ∈ S) (f : K →+* K) (action : f b = b^p)
    (fixed : (orbitPolynomial b N S).map f = orbitPolynomial b N S)
    (finite_order : IsOfFinOrder b) :
    ∃ j ∈ S, p ≡ N^j [MOD orderOf b] := by
  have initial : (orbitPolynomial b N S).eval b = 0 :=
    (orbit_root_iff b b N S).2 ⟨0, contains_zero, by simp⟩
  have transported : (orbitPolynomial b N S).eval (f b) = 0 := calc
    _ = ((orbitPolynomial b N S).map f).eval (f b) := by rw [fixed]
    _ = f ((orbitPolynomial b N S).eval b) := by rw [Polynomial.eval_map_apply]
    _ = 0 := by rw [initial, map_zero]
  obtain ⟨j, hj, eq⟩ := (orbit_root_iff b (f b) N S).1 transported
  exact ⟨j, hj, finite_order.pow_eq_pow_iff_modEq.mp (action.symm.trans eq)⟩

theorem geometric_marker_order {K : Type*} [Field K] (b : K) (r : ℕ) [Fact r.Prime]
    (nonzero : (r : K) ≠ 0) (power : b^r = 1)
    (sum : (∑ i ∈ Finset.range r, b^i) = 0) : orderOf b = r := by
  apply orderOf_eq_prime power
  intro one
  apply nonzero
  simpa [one] using sum

theorem coprime_marker_product {K : Type*} [Field K] (a b : K) (m n : ℕ)
    (ha : orderOf a = m) (hb : orderOf b = n) (cop : m.Coprime n) :
    orderOf (a*b) = m*n := by
  rw [← ha, ← hb] at cop ⊢
  exact (Commute.all a b).orderOf_mul_eq_mul_orderOf_of_coprime cop

end A154258.FrobeniusOrbits
