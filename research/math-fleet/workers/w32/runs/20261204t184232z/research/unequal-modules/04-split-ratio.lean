import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.PNat.Basic
import Mathlib.Tactic

namespace Fleet661

open scoped BigOperators

theorem splitPrimeProduct_squarefree (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) : Squarefree (∏ p ∈ P, p) := by
  apply Finset.squarefree_prod_of_pairwise_isCoprime
  · intro p hp q hq hpq
    exact Nat.coprime_iff_isRelPrime.mp
      ((Nat.coprime_primes (hP p hp).1 (hP q hq).1).mpr hpq)
  · intro p hp
    exact (hP p hp).1.prime.squarefree

theorem splitPrimeProduct_eq_sq_add_sq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) :
    ∃ a b : ℕ, (∏ p ∈ P, p) = a^2 + b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro p hp hthree
  rw [Nat.primeFactors_prod (fun p hp => (hP p hp).1)] at hp
  have hone := (hP p hp).2
  omega

theorem splitPrimeProduct_ratio_eq (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p % 4 = 1) :
    ((∏ p ∈ P, (2 * p - 1) : ℕ) : ℝ) / ((∏ p ∈ P, p : ℕ) : ℝ) =
      ∏ p ∈ P, (2 - 1 / (p : ℝ)) := by
  simp only [Nat.cast_prod, ← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro p hp
  have hpos := (hP p hp).1.pos
  have hsub : 1 ≤ 2 * p := by omega
  have hne : (p : ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  rw [Nat.cast_sub hsub, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  field_simp

theorem exists_split_squarefree_normZeroResidues_ratio_gt (C : ℝ) :
    ∃ M : ℕ+, Squarefree (M : ℕ) ∧
      (∀ p ∈ (M : ℕ).primeFactors, p % 4 = 1) ∧
      (∃ a b : ℕ, (M : ℕ) = a^2 + b^2) ∧
      C < (((normZeroResidues (ZMod (M : ℕ))).card - 1 : ℕ) : ℝ) / ((M : ℕ) : ℝ) := by
  classical
  obtain ⟨P, hP, hlarge⟩ := exists_prime_one_mod_four_split_product_gt (C + 1)
  let M : ℕ := ∏ p ∈ P, p
  let N : ℕ := ∏ p ∈ P, (2 * p - 1)
  have hM : 0 < M := Finset.prod_pos fun p hp => (hP p hp).1.pos
  have hN : 0 < N := by
    apply Finset.prod_pos
    intro p hp
    have := (hP p hp).1.pos
    omega
  let M' : ℕ+ := ⟨M, hM⟩
  let : NeZero M := ⟨hM.ne'⟩
  refine ⟨M', splitPrimeProduct_squarefree P hP, ?_, splitPrimeProduct_eq_sq_add_sq P hP, ?_⟩
  · intro p hp
    change p ∈ (∏ q ∈ P, q).primeFactors at hp
    rw [Nat.primeFactors_prod (fun q hq => (hP q hq).1)] at hp
    exact (hP p hp).2
  · change C < (((normZeroResidues (ZMod M)).card - 1 : ℕ) : ℝ) / (M : ℝ)
    have hcard : (normZeroResidues (ZMod M)).card = N :=
      splitPrimeProduct_normZeroResidues_card P M rfl hP
    have hr : (N : ℝ) / (M : ℝ) = ∏ p ∈ P, (2 - 1 / (p : ℝ)) :=
      splitPrimeProduct_ratio_eq P hP
    have hmpos : 0 < (M : ℝ) := by exact_mod_cast hM
    have hmone : (1 : ℝ) ≤ M := by exact_mod_cast (show 1 ≤ M from hM)
    have hdebit : 1 / (M : ℝ) ≤ 1 := (div_le_iff₀ hmpos).mpr (by simpa using hmone)
    rw [hcard, Nat.cast_sub (show 1 ≤ N from hN), Nat.cast_one, sub_div]
    linarith

end Fleet661
