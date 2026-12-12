import CanonicalR1
import SeedForestSuppliers
import SplitForestPrimeFactors
import lemmas.FreeComponentF2f3.Component

/-!
# Actual ordinary supply in a free component

Starting with the original unitary-perfect predicate, ordinary prime factors
have exactly one occurrence in the full numerator product. A binary divisor
and its reached ordinary successors therefore have no duplicate incidence
when none of these numerators supplies a repeated odd prime.

This is the arbitrary-repeated-prime extension of W154's supplier argument.
It reuses the unchanged canonical R1 balance, W154's `one_supplier`, and
788f's original forest definitions and binary-valuation function.
Formal adaptation: sess-20261211-2242-f2f3.
-/

namespace FreeComponentF2f3

open Erdos1052.SplitForestDyadic
open scoped BigOperators Classical

/-- The actual odd prime factors of `n` occurring exactly once. -/
noncomputable def ordinarySet (n : Nat) : Finset Nat :=
  n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)

/-- A duplicate-free list of the actual ordinary prime factors. -/
noncomputable def ordinaryPrimes (n : Nat) : List Nat :=
  (ordinarySet n).toList

/-- Every occurrence in the chosen binary divisor is retained initially. -/
def roots (C : Nat) : List Nat := C.primeFactorsList

/-- All odd prime occurrences in the successor, with their multiplicities. -/
def children (p : Nat) : List Nat :=
  (p + 1).primeFactorsList.filter (fun q => q != 2)

/-- The actual ordinary descendants of the chosen binary divisor. -/
noncomputable def vertices (n C : Nat) : List Nat :=
  componentVertices (ordinaryPrimes n) (roots C) children

/-- Zero repeated-prime charge in the divisor and its selected successors. -/
def Free (n C : Nat) : Prop :=
  ∀ r ∈ n.primeFactors, r ≠ 2 → 2 ≤ n.factorization r →
    ¬ r ∣ C ∧ ∀ p ∈ vertices n C, ¬ r ∣ p + 1

theorem ordinaryPrimes_mem_iff {n p : Nat} :
    p ∈ ordinaryPrimes n ↔
      p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 := by
  simp only [ordinaryPrimes, Finset.mem_toList, ordinarySet, Finset.mem_filter]

theorem ordinaryPrimes_nodup (n : Nat) : (ordinaryPrimes n).Nodup :=
  Finset.nodup_toList _

theorem vertices_subset (n C : Nat) : vertices n C ⊆ ordinaryPrimes n :=
  componentVertices_subset _ _ _

theorem vertices_ordinary {n C p : Nat} (hp : p ∈ vertices n C) :
    p ∈ n.primeFactors ∧ p ≠ 2 ∧ n.factorization p = 1 :=
  ordinaryPrimes_mem_iff.mp (vertices_subset n C hp)

theorem vertices_nodup (n C : Nat) : (vertices n C).Nodup :=
  componentVertices_nodup _ _ (ordinaryPrimes_nodup n)

theorem vertices_prime {n C p : Nat} (hp : p ∈ vertices n C) : p.Prime :=
  (Nat.mem_primeFactors.mp (vertices_ordinary hp).1).1

theorem vertices_positive {n C p : Nat} (hp : p ∈ vertices n C) : 0 < p :=
  (vertices_prime hp).pos

theorem vertices_odd {n C p : Nat} (hp : p ∈ vertices n C) : Odd p :=
  (vertices_prime hp).odd_of_ne_two (vertices_ordinary hp).2.1

/-- An ordinary prime still has exponent one in the full product `2*n`. -/
theorem ordinary_twice_factorization {n q : Nat}
    (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ ordinaryPrimes n) :
    (2 * n).factorization q = 1 := by
  obtain ⟨member, neTwo, once⟩ := ordinaryPrimes_mem_iff.mp hq
  have prime := (Nat.mem_primeFactors.mp member).1
  have avoids : ¬ q ∣ 2 := fun hd =>
    neTwo ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp hd)
  rw [Nat.factorization_mul (by decide : (2 : Nat) ≠ 0) h.2.ne',
    Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd avoids, zero_add]
  exact once

/-- The original full unitary product supplies an ordinary prime in one indexed
numerator, with exponent one there and zero in every other numerator. -/
theorem ordinary_unique_supplier {n q : Nat}
    (h : Erdos1052.IsUnitaryPerfect n) (hq : q ∈ ordinaryPrimes n) :
    ∃ p ∈ n.primeFactors, (1 + p ^ n.factorization p).factorization q = 1 ∧
      (∀ r ∈ n.primeFactors, q ∣ 1 + r ^ n.factorization r ↔ r = p) ∧
      ∀ r ∈ n.primeFactors, r ≠ p →
        (1 + r ^ n.factorization r).factorization q = 0 := by
  have prime := (Nat.mem_primeFactors.mp (ordinaryPrimes_mem_iff.mp hq).1).1
  apply SeedForestSuppliers.one_supplier prime
    (fun p _ => by omega : ∀ p ∈ n.primeFactors, 0 < 1 + p ^ n.factorization p)
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h]
  exact ordinary_twice_factorization h hq

/-- Each original prime-power numerator divides the full unitary product. -/
theorem numerator_dvd {n p : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (hp : p ∈ n.primeFactors) : p ^ n.factorization p + 1 ∣ 2 * n := by
  have hd := Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hp
  rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  simpa only [Nat.add_comm 1] using hd

private theorem odd_prime_dvd {n q : Nat} (prime : q.Prime) (neTwo : q ≠ 2)
    (divides : q ∣ 2 * n) : q ∣ n := by
  rcases prime.dvd_mul.mp divides with left | right
  · exact False.elim (neTwo ((Nat.prime_dvd_prime_iff_eq prime Nat.prime_two).mp left))
  · exact right

private theorem binary_positive {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) : 0 < n.factorization 2 :=
  Nat.prime_two.factorization_pos_of_dvd h.2.ne' even

private theorem binary_mem {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) : 2 ∈ n.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even, h.2.ne'⟩

/-- A binary divisor is odd whenever the ambient number is even. -/
theorem roots_away_two {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) : ¬ 2 ∣ C := by
  intro divides
  have power : 2 ∣ 2 ^ n.factorization 2 :=
    dvd_pow_self 2 (binary_positive h even).ne'
  have impossible := Nat.dvd_sub (divides.trans binary) power
  have one : (2 : Nat) ∣ 1 := by simpa using impossible
  exact (by decide : ¬ (2 : Nat) ∣ 1) one

/-- Zero charge makes every prime occurrence of the binary divisor ordinary. -/
theorem roots_mem {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    roots C ⊆ ordinaryPrimes n := by
  intro q hq
  have prime : q.Prime := Nat.prime_of_mem_primeFactorsList hq
  have divides : q ∣ C := Nat.dvd_of_mem_primeFactorsList hq
  have neTwo : q ≠ 2 := fun equality => roots_away_two h even binary (equality ▸ divides)
  have inNumber : q ∣ n := odd_prime_dvd prime neTwo
    (divides.trans (binary.trans (numerator_dvd h (binary_mem h even))))
  have member := Nat.mem_primeFactors.mpr ⟨prime, inNumber, h.2.ne'⟩
  have positive := prime.factorization_pos_of_dvd h.2.ne' inNumber
  have small : ¬ 2 ≤ n.factorization q := fun repeated =>
    (free q member neTwo repeated).1 divides
  exact ordinaryPrimes_mem_iff.mpr ⟨member, neTwo, by omega⟩

/-- Zero charge also makes every odd successor occurrence an ordinary child. -/
theorem children_mem {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (free : Free n C) {p : Nat} (hp : p ∈ vertices n C) :
    children p ⊆ ordinaryPrimes n := by
  intro q hq
  obtain ⟨factor, odd⟩ := List.mem_filter.mp hq
  have neTwo : q ≠ 2 := by simpa using odd
  have prime : q.Prime := Nat.prime_of_mem_primeFactorsList factor
  have divides : q ∣ p + 1 := Nat.dvd_of_mem_primeFactorsList factor
  obtain ⟨parent, _, once⟩ := vertices_ordinary hp
  have successor : p + 1 ∣ 2 * n := by
    simpa only [once, pow_one] using numerator_dvd h parent
  have inNumber := odd_prime_dvd prime neTwo (divides.trans successor)
  have member := Nat.mem_primeFactors.mpr ⟨prime, inNumber, h.2.ne'⟩
  have positive := prime.factorization_pos_of_dvd h.2.ne' inNumber
  have small : ¬ 2 ≤ n.factorization q := fun repeated =>
    (free q member neTwo repeated).2 p hp divides
  exact ordinaryPrimes_mem_iff.mpr ⟨member, neTwo, by omega⟩

/-- The prime factor list retains exactly the chosen divisor's product. -/
theorem roots_prod {C : Nat} (nonzero : C ≠ 0) : (roots C).prod = C :=
  Nat.prod_primeFactorsList nonzero

private theorem split_binary_product (xs : List Nat) :
    xs.prod = 2 ^ xs.count 2 * (xs.filter (fun q => q != 2)).prod := by
  induction xs with
  | nil => simp
  | cons q qs ih =>
    by_cases equality : q = 2
    · subst q
      simp [ih, Nat.pow_succ, Nat.mul_comm, Nat.mul_assoc]
    · have keep : (q != 2) = true := by simpa using equality
      rw [List.filter_cons_of_pos (p := fun r : Nat => r != 2) keep,
        List.prod_cons, ih, List.prod_cons,
        List.count_cons_of_ne equality]
      ac_rfl

/-- The binary label and all odd children give the exact successor factor. -/
theorem children_factorization (p : Nat) :
    p + 1 = 2 ^ successorBin p * (children p).prod :=
  (Nat.prod_primeFactorsList (Nat.succ_ne_zero p)).symm.trans
    (split_binary_product (p + 1).primeFactorsList)

/-- Every selected prime contributes a strictly positive binary label. -/
theorem vertices_binary_positive {n C p : Nat} (hp : p ∈ vertices n C) :
    0 < successorBin p := by
  have even : 2 ∣ p + 1 := by
    obtain ⟨k, hk⟩ := vertices_odd hp
    omega
  change 0 < (p + 1).primeFactorsList.count 2
  rw [Nat.primeFactorsList_count_eq]
  exact Nat.prime_two.factorization_pos_of_dvd (Nat.succ_ne_zero p) even

/-- The product of the odd child occurrences divides its actual successor. -/
theorem children_prod_dvd (p : Nat) : (children p).prod ∣ p + 1 := by
  have hd : (children p).prod ∣ (p + 1).primeFactorsList.prod :=
    List.Sublist.prod_dvd_prod List.filter_sublist
  simpa only [Nat.prod_primeFactorsList (Nat.succ_ne_zero p)] using hd

private theorem children_product_dvd (ps : List Nat) :
    (ps.flatMap children).prod ∣ eulerNum ps := by
  induction ps with
  | nil => simp [eulerNum]
  | cons p ps ih =>
    change (children p ++ ps.flatMap children).prod ∣ (p + 1) * eulerNum ps
    rw [List.prod_append]
    exact Nat.mul_dvd_mul (children_prod_dvd p) ih

/-- The selected ordinary numerators and the binary numerator are distinct
factors in the original unitary product. -/
theorem selected_numerators_dvd {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) :
    (2 ^ n.factorization 2 + 1) * eulerNum (vertices n C) ∣ 2 * n := by
  classical
  let T := (vertices n C).toFinset
  have away : 2 ∉ T := by
    intro member
    exact (vertices_ordinary (List.mem_toFinset.mp member)).2.1 rfl
  have subset : insert 2 T ⊆ n.primeFactors := by
    intro p hp
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact binary_mem h even
    · exact (vertices_ordinary (List.mem_toFinset.mp hp)).1
  have hd := Finset.prod_dvd_prod_of_subset (insert 2 T) n.primeFactors
    (fun p => 1 + p ^ n.factorization p) subset
  rw [Finset.prod_insert away, OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul h] at hd
  have selected : (∏ p ∈ T, (1 + p ^ n.factorization p)) = eulerNum (vertices n C) := by
    calc
      _ = ∏ p ∈ T, (p + 1) := Finset.prod_congr rfl (fun p hp => by
        rw [(vertices_ordinary (List.mem_toFinset.mp hp)).2.2, pow_one, Nat.add_comm])
      _ = _ := List.prod_toFinset Nat.succ (vertices_nodup n C)
  simpa only [selected, Nat.add_comm 1] using hd

/-- Even before freeness is used, all incidences lie inside the numerator
product of the chosen binary factor and its distinct ordinary parents. -/
theorem incidence_prod_dvd {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) :
    (roots C ++ (vertices n C).flatMap children).prod ∣ 2 * n := by
  have nonzero : C ≠ 0 := by
    intro zero
    rw [zero] at binary
    simpa using binary
  rw [List.prod_append, roots_prod nonzero]
  exact (Nat.mul_dvd_mul binary (children_product_dvd (vertices n C))).trans
    (selected_numerators_dvd h even)

/-- Every actual root or child occurrence is ordinary under zero charge. -/
theorem incidence_mem {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    roots C ++ (vertices n C).flatMap children ⊆ ordinaryPrimes n := by
  intro q hq
  rcases List.mem_append.mp hq with root | child
  · exact roots_mem h even binary free root
  · obtain ⟨p, hp, edge⟩ := List.mem_flatMap.mp child
    exact children_mem h free hp edge

/-- Multiplicity one in the genuine full unitary product prevents both repeated
roots and every collision between root and child occurrences. -/
theorem incidence_nodup {n C : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (even : 2 ∣ n) (binary : C ∣ 2 ^ n.factorization 2 + 1) (free : Free n C) :
    (roots C ++ (vertices n C).flatMap children).Nodup := by
  let xs := roots C ++ (vertices n C).flatMap children
  have members : xs ⊆ ordinaryPrimes n := incidence_mem h even binary free
  have prime : ∀ p ∈ xs, p.Prime := fun p hp =>
    (Nat.mem_primeFactors.mp (ordinaryPrimes_mem_iff.mp (members hp)).1).1
  have factorization : xs.Perm xs.prod.primeFactorsList :=
    Nat.primeFactorsList_unique rfl prime
  have sublist : xs.prod.primeFactorsList <+ (2 * n).primeFactorsList :=
    Nat.primeFactorsList_sublist_of_dvd (incidence_prod_dvd h even binary)
      (Nat.mul_ne_zero (by decide) h.2.ne')
  apply List.nodup_iff_count.mpr
  intro q
  by_cases member : q ∈ xs
  · calc
      xs.count q = xs.prod.primeFactorsList.count q := factorization.count_eq q
      _ ≤ (2 * n).primeFactorsList.count q := sublist.count_le q
      _ = 1 := by
        rw [Nat.primeFactorsList_count_eq]
        exact ordinary_twice_factorization h (members member)
  · exact (List.count_eq_zero_of_not_mem member).le.trans (by decide)

end FreeComponentF2f3
