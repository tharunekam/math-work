import FactorWitness
import FactorListBound
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace OeisA67599Research

def decimalWidth (n : Nat) : Nat :=
  10 ^ (Nat.digits 10 n).length

def canonicalFactorBlock (n p : Nat) : FactorBlock :=
  ⟨p, n.primeFactorsList.count p, decimalWidth p,
    decimalWidth (n.primeFactorsList.count p)⟩

def canonicalFactorBlocks (n : Nat) : List FactorBlock :=
  n.primeFactorsList.dedup.map (canonicalFactorBlock n)

private theorem factorCode_map_canonical (n : Nat) (ps : List Nat) (c : Nat) :
    factorCode (ps.map (canonicalFactorBlock n)) c =
      (ps.flatMap (fun p => [p, n.primeFactorsList.count p])).foldl
        OeisA67599.concatenateNats c := by
  induction ps generalizing c with
  | nil => rfl
  | cons p ps ih =>
      change factorCode (ps.map (canonicalFactorBlock n))
          ((c * decimalWidth p + p) * decimalWidth (n.primeFactorsList.count p) +
            n.primeFactorsList.count p) =
        (ps.flatMap (fun r => [r, n.primeFactorsList.count r])).foldl
          OeisA67599.concatenateNats
          ((c * decimalWidth p + p) * decimalWidth (n.primeFactorsList.count p) +
            n.primeFactorsList.count p)
      exact ih _

/-- The abstract block encoder is exactly the registered decimal encoder. -/
theorem registered_encoding_eq_factorCode {n : Nat} (hn : 2 ≤ n) :
    OeisA67599.a n = factorCode (canonicalFactorBlocks n) 0 := by
  unfold OeisA67599.a
  rw [if_neg (Nat.not_lt.mpr hn)]
  exact (factorCode_map_canonical n n.primeFactorsList.dedup 0).symm

private theorem factorProduct_map_canonical (n : Nat) (ps : List Nat) :
    factorProduct (ps.map (canonicalFactorBlock n)) =
      (ps.map (fun p => p ^ n.primeFactorsList.count p)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      simpa only [factorProduct, canonicalFactorBlock, List.map_cons,
        List.foldr_cons, List.prod_cons] using
        congrArg (fun x => p ^ n.primeFactorsList.count p * x) ih

/-- The product represented by the canonical block list is the original integer. -/
theorem registered_product_eq {n : Nat} (hn : n ≠ 0) :
    factorProduct (canonicalFactorBlocks n) = n := by
  have hset : n.primeFactorsList.dedup.toFinset = n.primeFactors := by
    ext p
    simp only [List.mem_toFinset, List.mem_dedup,
      Nat.mem_primeFactors_iff_mem_primeFactorsList]
  have hprod := List.prod_toFinset (fun p => p ^ n.factorization p)
    (List.nodup_dedup n.primeFactorsList)
  rw [hset] at hprod
  calc
    factorProduct (canonicalFactorBlocks n) =
        (n.primeFactorsList.dedup.map
          (fun p => p ^ n.primeFactorsList.count p)).prod :=
      factorProduct_map_canonical n n.primeFactorsList.dedup
    _ = (n.primeFactorsList.dedup.map (fun p => p ^ n.factorization p)).prod := by
      simp only [Nat.primeFactorsList_count_eq]
    _ = n.primeFactors.prod (fun p => p ^ n.factorization p) := hprod.symm
    _ = n := (Nat.prod_primeFactors_pow_factorization hn).symm

theorem decimal_lt_width (n : Nat) : n < decimalWidth n :=
  Nat.lt_base_pow_length_digits (by decide : 1 < 10)

theorem decimal_width_le {n : Nat} (hn : n ≠ 0) :
    decimalWidth n ≤ 10 * n :=
  Nat.base_pow_length_digits_le 10 n (by decide) hn

theorem decimal_width_small {n : Nat} (hn : n < 10) :
    decimalWidth n ≤ 10 := by
  have hlen : (Nat.digits 10 n).length ≤ 1 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr (by simpa using hn)
  have cases : (Nat.digits 10 n).length = 0 ∨ (Nat.digits 10 n).length = 1 := by
    omega
  rcases cases with h | h <;> simp [decimalWidth, h]

theorem decimal_width_two_digits {n : Nat} (hn : n < 100) :
    decimalWidth n ≤ 100 := by
  have hlen : (Nat.digits 10 n).length ≤ 2 :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr (by simpa using hn)
  have cases : (Nat.digits 10 n).length = 0 ∨
      (Nat.digits 10 n).length = 1 ∨ (Nat.digits 10 n).length = 2 := by
    omega
  rcases cases with h | h | h <;> simp [decimalWidth, h]

/-- Every registered block has a positive prime and exponent with the exact widths. -/
theorem canonical_block_conditions {n : Nat} {b : FactorBlock}
    (hb : b ∈ canonicalFactorBlocks n) :
    Nat.Prime b.prime ∧ 0 < b.exponent ∧
      b.prime < b.primeWidth ∧ b.exponent < b.exponentWidth ∧
      b.primeWidth ≤ 10 * b.prime ∧
      b.exponentWidth ≤ 10 * b.exponent ∧
      (b.prime < 100 → b.primeWidth ≤ 100) ∧
      (b.exponent < 10 → b.exponentWidth ≤ 10) := by
  rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
  have hpin : p ∈ n.primeFactorsList := List.mem_dedup.mp hp
  have hprime : Nat.Prime p := Nat.prime_of_mem_primeFactorsList hpin
  have hcount : 0 < n.primeFactorsList.count p := List.count_pos_iff.mpr hpin
  exact ⟨hprime, hcount, decimal_lt_width p, decimal_lt_width _,
    decimal_width_le hprime.ne_zero, decimal_width_le (by omega),
    decimal_width_two_digits, decimal_width_small⟩

theorem canonical_primes_nodup (n : Nat) :
    n.primeFactorsList.dedup.Nodup :=
  List.nodup_dedup _

theorem canonical_primes_sorted (n : Nat) :
    n.primeFactorsList.dedup.Pairwise (· ≤ ·) :=
  (Nat.primeFactorsList_sorted n).pairwise.sublist (List.dedup_sublist _)

theorem registered_exponent_power (n k p : Nat) :
    (n ^ k).primeFactorsList.count p = k * n.primeFactorsList.count p := by
  simp only [Nat.primeFactorsList_count_eq, Nat.factorization_pow,
    Finsupp.smul_apply, nsmul_eq_mul]

/-- Canonical exponents of a square are all even. -/
theorem canonical_square_exponent_even (m : Nat) {b : FactorBlock}
    (hb : b ∈ canonicalFactorBlocks (m ^ 2)) : Even b.exponent := by
  rcases List.mem_map.mp hb with ⟨p, _, rfl⟩
  change Even ((m ^ 2).primeFactorsList.count p)
  rw [registered_exponent_power]
  exact ⟨m.primeFactorsList.count p, by omega⟩

/-- Powers of order at least three have cube-full canonical block lists. -/
theorem canonical_power_exponent_ge (m k : Nat) (hk : 3 ≤ k)
    {b : FactorBlock} (hb : b ∈ canonicalFactorBlocks (m ^ k)) :
    3 ≤ b.exponent := by
  rcases List.mem_map.mp hb with ⟨p, hp, rfl⟩
  have hpin : p ∈ (m ^ k).primeFactorsList := List.mem_dedup.mp hp
  have hpositive : 0 < (m ^ k).primeFactorsList.count p := List.count_pos_iff.mpr hpin
  have hcount : 1 ≤ m.primeFactorsList.count p := by
    by_contra h
    have hz : m.primeFactorsList.count p = 0 := by omega
    rw [registered_exponent_power, hz, Nat.mul_zero] at hpositive
    omega
  change 3 ≤ (m ^ k).primeFactorsList.count p
  rw [registered_exponent_power]
  exact Nat.le_trans hk (by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left k hcount)

end OeisA67599Research
