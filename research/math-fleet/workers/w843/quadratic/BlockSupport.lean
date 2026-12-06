import Mathlib

/-! Bounds for the number and size of squarefree prime products in a block sieve. -/

namespace Fleet687.Bonferroni

open Finset

/-- A finite set of primes can be recovered from its product, including the empty set. -/
theorem recover_prime_subset (T : Finset ℕ) (primes : ∀ p ∈ T, p.Prime) :
    (∏ p ∈ T, p).primeFactors = T := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert p T outside ih =>
    have hp := primes p (mem_insert_self _ _)
    have rest : ∀ q ∈ T, Nat.Prime q := fun q h => primes q (mem_insert_of_mem h)
    have nz : (∏ q ∈ T, q) ≠ 0 := (Finset.prod_pos fun q h => (rest q h).pos).ne'
    rw [prod_insert outside, Nat.primeFactors_mul hp.ne_zero nz, hp.primeFactors, ih rest]
    simp

/-- If every subset consists of distinct primes and its product is at most D,
the whole family contains at most D distinct subsets. -/
theorem prime_support_card_le (F : Finset (Finset ℕ)) (D : ℕ)
    (primes : ∀ T ∈ F, ∀ p ∈ T, p.Prime)
    (bounded : ∀ T ∈ F, (∏ p ∈ T, p) ≤ D) : F.card ≤ D := by
  classical
  let value (T : Finset ℕ) := ∏ p ∈ T, p
  have distinguish : Set.InjOn value (F : Set (Finset ℕ)) := by
    intro S hS T hT same
    calc
      S = (value S).primeFactors := (recover_prime_subset S (primes S hS)).symm
      _ = (value T).primeFactors := congrArg Nat.primeFactors same
      _ = T := recover_prime_subset T (primes T hT)
  have inside : F.image value ⊆ Icc 1 D := by
    intro n hn
    obtain ⟨T, hT, rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨Finset.prod_pos (fun p hp => (primes T hT p hp).pos), bounded T hT⟩
  calc
    F.card = (F.image value).card := (Finset.card_image_of_injOn distinguish).symm
    _ ≤ (Icc 1 D).card := Finset.card_le_card inside
    _ = D := by simp

/-- Exact finite geometric first moment used for the largest possible modulus
in the polynomial sieve. The positive remainder accounts for all omitted scales. -/
theorem block_exponent_sum (m : ℕ) :
    (∑ j ∈ range m, (15+2*j)*2^(m-j)) + (4*m+34) = 34*2^m := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    have doubled : (∑ j ∈ range m, (15+2*j)*2^(m+1-j)) =
        2*(∑ j ∈ range m, (15+2*j)*2^(m-j)) := by
      rw [Finset.mul_sum]
      apply sum_congr rfl
      intro j hj
      have lt := mem_range.mp hj
      rw [show m+1-j = (m-j)+1 by omega, pow_succ]
      ring
    rw [sum_range_succ, doubled, show m+1-m = 1 by omega, pow_one, pow_succ]
    omega

/-- Every term selecting at most 15+2j primes from block j has odd-prime
product at most (2^(2^m))^34. This estimate is uniform in the number of blocks. -/
theorem block_product_size (m : ℕ) (S : ℕ → Finset ℕ)
    (count : ∀ j ∈ range m, (S j).card ≤ 15+2*j)
    (size : ∀ j ∈ range m, ∀ p ∈ S j, p ≤ 2^(2^(m-j))) :
    (∏ j ∈ range m, ∏ p ∈ S j, p) ≤ (2^(2^m))^34 := by
  have each (j : ℕ) (hj : j ∈ range m) :
      (∏ p ∈ S j, p) ≤ 2^((15+2*j)*2^(m-j)) := by
    calc
      _ ≤ ∏ _p ∈ S j, 2^(2^(m-j)) :=
        Finset.prod_le_prod' fun p hp => size j hj p hp
      _ = (2^(2^(m-j)))^(S j).card := by simp
      _ ≤ (2^(2^(m-j)))^(15+2*j) :=
        Nat.pow_le_pow_right (by positivity) (count j hj)
      _ = _ := by rw [← pow_mul, Nat.mul_comm]
  calc
    _ ≤ ∏ j ∈ range m, 2^((15+2*j)*2^(m-j)) := Finset.prod_le_prod' each
    _ = 2^(∑ j ∈ range m, (15+2*j)*2^(m-j)) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ 2^(34*2^m) := Nat.pow_le_pow_right (by decide) (by have h := block_exponent_sum m; omega)
    _ = _ := by rw [← pow_mul, Nat.mul_comm]

end Fleet687.Bonferroni

#print axioms Fleet687.Bonferroni.recover_prime_subset
#print axioms Fleet687.Bonferroni.prime_support_card_le
#print axioms Fleet687.Bonferroni.block_exponent_sum
#print axioms Fleet687.Bonferroni.block_product_size
