import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Algebra.Star.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
An exact helper for the Gaussian-sign construction considered for Erdős 126.
This file proves a factorization and its prime-support consequence only.
It does not bound the number of primes in the factors, prove the little-o
conjecture, or constitute an official submission for that conjecture.
-/

namespace Erdos126GaussianResearch

open scoped BigOperators

theorem real_pair_factor (u v : GaussianInt) :
    (u * v).re + (u * star v).re = 2 * u.re * v.re := by
  simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  ring

theorem real_difference_factor (u v : GaussianInt) :
    (u * v).re - (u * star v).re = -2 * u.im * v.im := by
  simp only [Zsqrtd.re_mul, Zsqrtd.re_star, Zsqrtd.im_star]
  ring

def signedFactor {ι : Type*} (z : ι → GaussianInt) (σ : ι → Bool) (i : ι) :
    GaussianInt := if σ i then z i else star (z i)

theorem signedFactor_eq_of_eq {ι : Type*} (z : ι → GaussianInt)
    (σ τ : ι → Bool) (i : ι) (h : σ i = τ i) :
    signedFactor z τ i = signedFactor z σ i := by
  simp only [signedFactor, h]

theorem signedFactor_eq_star_of_ne {ι : Type*} (z : ι → GaussianInt)
    (σ τ : ι → Bool) (i : ι) (h : σ i ≠ τ i) :
    signedFactor z τ i = star (signedFactor z σ i) := by
  cases hσ : σ i <;> cases hτ : τ i <;> simp_all [signedFactor]

/-- For two sign choices, the product on agreeing coordinates is unchanged,
and the product on disagreeing coordinates is conjugated. -/
theorem signed_products_factor {ι : Type*} [Fintype ι]
    (z : ι → GaussianInt) (σ τ : ι → Bool) :
    let u := ∏ i ∈ Finset.univ.filter (fun i => σ i = τ i), signedFactor z σ i
    let v := ∏ i ∈ Finset.univ.filter (fun i => σ i ≠ τ i), signedFactor z σ i
    (∏ i, signedFactor z σ i) = u * v ∧
      (∏ i, signedFactor z τ i) = u * star v := by
  classical
  dsimp only
  constructor
  · exact (Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => σ i = τ i) (signedFactor z σ)).symm
  · rw [star_prod]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i => σ i = τ i) (signedFactor z τ)]
    congr 1
    · apply Finset.prod_congr rfl
      intro i hi
      exact signedFactor_eq_of_eq z σ τ i (Finset.mem_filter.mp hi).2
    · apply Finset.prod_congr rfl
      intro i hi
      exact signedFactor_eq_star_of_ne z σ τ i (Finset.mem_filter.mp hi).2

/-- The exact pair-sum identity for arbitrary finite sign patterns. -/
theorem signed_real_pair_factor {ι : Type*} [Fintype ι]
    (z : ι → GaussianInt) (σ τ : ι → Bool) :
    (∏ i, signedFactor z σ i).re + (∏ i, signedFactor z τ i).re =
      2 * (∏ i ∈ Finset.univ.filter (fun i => σ i = τ i), signedFactor z σ i).re *
        (∏ i ∈ Finset.univ.filter (fun i => σ i ≠ τ i), signedFactor z σ i).re := by
  classical
  obtain ⟨hσ, hτ⟩ := signed_products_factor z σ τ
  rw [hσ, hτ]
  exact real_pair_factor _ _

/-- Every prime in a nonnegative pair sum comes from 2 or a partial real factor.
The statement uses absolute values, so it also covers arbitrary integer real parts. -/
theorem prime_support_pair {p : ℕ} (hp : p.Prime) (u v : GaussianInt)
    (h : p ∣ Int.natAbs ((u * v).re + (u * star v).re)) :
    p = 2 ∨ p ∣ u.re.natAbs ∨ p ∣ v.re.natAbs := by
  rw [real_pair_factor, Int.natAbs_mul, Int.natAbs_mul] at h
  change p ∣ 2 * u.re.natAbs * v.re.natAbs at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

theorem signed_real_pair_prime_support {ι : Type*} [Fintype ι]
    (z : ι → GaussianInt) (σ τ : ι → Bool) {p : ℕ} (hp : p.Prime)
    (h : p ∣ Int.natAbs
      ((∏ i, signedFactor z σ i).re + (∏ i, signedFactor z τ i).re)) :
    p = 2 ∨
      p ∣ (∏ i ∈ Finset.univ.filter (fun i => σ i = τ i), signedFactor z σ i).re.natAbs ∨
      p ∣ (∏ i ∈ Finset.univ.filter (fun i => σ i ≠ τ i), signedFactor z σ i).re.natAbs := by
  classical
  obtain ⟨hσ, hτ⟩ := signed_products_factor z σ τ
  rw [hσ, hτ] at h
  exact prime_support_pair hp _ _ h

theorem natAbs_pair_choice (a b : ℤ) :
    a.natAbs + b.natAbs = (a + b).natAbs ∨
      a.natAbs + b.natAbs = (a - b).natAbs := by
  omega

theorem prime_support_difference {p : ℕ} (hp : p.Prime) (u v : GaussianInt)
    (h : p ∣ Int.natAbs ((u * v).re - (u * star v).re)) :
    p = 2 ∨ p ∣ u.im.natAbs ∨ p ∣ v.im.natAbs := by
  rw [real_difference_factor, Int.natAbs_mul, Int.natAbs_mul] at h
  change p ∣ 2 * u.im.natAbs * v.im.natAbs at h
  rcases hp.dvd_mul.mp h with h | h
  · rcases hp.dvd_mul.mp h with h | h
    · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
    · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-- Taking absolute values of the real parts needs both real and imaginary
partial factors. This version applies without a same-sign hypothesis. -/
theorem abs_real_pair_prime_support {p : ℕ} (hp : p.Prime) (u v : GaussianInt)
    (h : p ∣ (u * v).re.natAbs + (u * star v).re.natAbs) :
    p = 2 ∨ p ∣ u.re.natAbs ∨ p ∣ v.re.natAbs ∨
      p ∣ u.im.natAbs ∨ p ∣ v.im.natAbs := by
  rcases natAbs_pair_choice (u * v).re (u * star v).re with he | he
  · rw [he] at h
    rcases prime_support_pair hp u v h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
  · rw [he] at h
    rcases prime_support_difference hp u v h with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

theorem signed_abs_real_pair_prime_support {ι : Type*} [Fintype ι]
    (z : ι → GaussianInt) (σ τ : ι → Bool) {p : ℕ} (hp : p.Prime)
    (h : p ∣ (∏ i, signedFactor z σ i).re.natAbs +
      (∏ i, signedFactor z τ i).re.natAbs) :
    let u := ∏ i ∈ Finset.univ.filter (fun i => σ i = τ i), signedFactor z σ i
    let v := ∏ i ∈ Finset.univ.filter (fun i => σ i ≠ τ i), signedFactor z σ i
    p = 2 ∨ p ∣ u.re.natAbs ∨ p ∣ v.re.natAbs ∨
      p ∣ u.im.natAbs ∨ p ∣ v.im.natAbs := by
  classical
  obtain ⟨hσ, hτ⟩ := signed_products_factor z σ τ
  rw [hσ, hτ] at h
  exact abs_real_pair_prime_support hp _ _ h

#print axioms real_pair_factor
#print axioms real_difference_factor
#print axioms signed_products_factor
#print axioms signed_real_pair_factor
#print axioms prime_support_pair
#print axioms signed_real_pair_prime_support
#print axioms natAbs_pair_choice
#print axioms prime_support_difference
#print axioms abs_real_pair_prime_support
#print axioms signed_abs_real_pair_prime_support

end Erdos126GaussianResearch
