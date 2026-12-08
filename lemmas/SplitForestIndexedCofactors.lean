import SplitForestCyclotomicProduct
import SplitForestCyclotomicIndices
import SplitForestCyclotomicSector

/-!
# The ordinary forest attached to each cyclotomic index

The index 2 supplies the halved linear factor. All other indices supply
their full cyclotomic value, and the selected forests have these exact root
products. This makes the valuation deficit apply to every actual factor.
-/

namespace Erdos1052.SplitForestDyadic

open Polynomial

noncomputable def cofactorIndices (d : Nat) : List Nat := 2 :: ((extraIndices d).erase 2).toList

noncomputable def indexedCofactor (A j : Nat) : Nat :=
  if j = 2 then (A + 1) / 2 else cycloValue A j

def halvingBit (j : Nat) : Nat := if j = 2 then 1 else 0

private theorem twoIndex {d : Nat} (odd : Odd d) : 2 ∈ extraIndices d := by
  obtain ⟨t, eq⟩ := odd
  exact Finset.mem_sdiff.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.dvd_mul_right 2 d, by omega⟩,
    fun h => (by omega : ¬ 2 ∣ d) (Nat.dvd_of_mem_divisors h)⟩

/-- Order the factors with the unique halved factor first. -/
theorem indexedCofactors (A d : Nat) :
    (cofactorIndices d).map (indexedCofactor A) = oddCofactors A d := by
  simp only [cofactorIndices, List.map_cons, oddCofactors, indexedCofactor, if_pos rfl]
  congr 1
  apply List.map_congr_left
  intro j hj
  have neq := (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1
  simp [neq]

/-- The list has exactly the divisor count of d and its degrees sum to d. -/
theorem cofactorIndexTotals {d : Nat} (odd : Odd d) :
    (cofactorIndices d).length = d.divisors.card ∧
      ((cofactorIndices d).map Nat.totient).sum = d ∧
      ((cofactorIndices d).map halvingBit).sum = 1 := by
  have hi := twoIndex odd
  obtain ⟨t, ht⟩ := odd
  have oddD : Odd d := ⟨t, ht⟩
  have bits : ∀ j ∈ ((extraIndices d).erase 2).toList, halvingBit j = 0 := by
    intro j hj
    simp [halvingBit, (Finset.mem_erase.mp (Finset.mem_toList.mp hj)).1]
  have zeros : (((extraIndices d).erase 2).toList.map halvingBit).sum = 0 := by
    exact List.sum_eq_zero_iff_forall_eq_zero_nat.mpr (fun x hx => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      exact bits j hj)
  refine ⟨?_, ?_, ?_⟩
  · simpa only [cofactorIndices, List.length_cons, Finset.length_toList,
      Finset.card_erase_add_one hi] using extraCount oddD
  · simp only [cofactorIndices, List.map_cons, List.sum_cons, Finset.sum_map_toList]
    rw [Finset.add_sum_erase _ _ hi]
    exact extraDegrees (by omega)
  · simpa only [cofactorIndices, List.map_cons, List.sum_cons, halvingBit, if_pos rfl,
      Nat.add_zero] using congrArg (1 + ·) zeros

private theorem memIndex {j d : Nat} (odd : Odd d) (member : j ∈ cofactorIndices d) :
    j ∈ extraIndices d := by
  rcases List.mem_cons.mp member with rfl | h
  · exact twoIndex odd
  · exact Finset.mem_of_mem_erase (Finset.mem_toList.mp h)

/-- Every selected root product has its true cyclotomic value and is greater than one. -/
theorem indexedRootSize {A j : Nat} (base : 3 ≤ A) (odd : A % 4 = 1) (index : 1 < j) :
    2 ^ halvingBit j * indexedCofactor A j = cycloValue A j ∧ 1 < indexedCofactor A j := by
  by_cases hj : j = 2
  · subst j
    have cast : ((A + 1 : Nat) : ℤ) = (A : ℤ) + 1 := by simp
    have value : cycloValue A 2 = A + 1 := by
      rw [cycloValue, cyclotomic_two, eval_add, eval_X, eval_one, ← cast]
      rfl
    simp only [halvingBit, indexedCofactor, if_pos rfl, pow_one, value]
    omega
  · have large := Polynomial.sub_one_lt_natAbs_cyclotomic_eval index (by omega : A ≠ 1)
    refine ⟨by simp [halvingBit, indexedCofactor, hj], ?_⟩
    simp only [indexedCofactor, if_neg hj, cycloValue]
    omega

/-- A divisor of the level supplies nonempty prime-root sectors, all with
positive valuation deficits and the strict small-deficit gap. -/
theorem indexedSectorDeficits {S : List Nat} {a e k d t : Nat} (nd : S.Nodup)
    (primes : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53) (oddS : ∀ p ∈ S, p % 2 = 1)
    (unitary : (2 ^ a + 1) * (53 ^ e + 1) * eulerNum S = 2 * 2 ^ a * 53 ^ e * S.prod)
    (binary : 65 ∣ 2 ^ a + 1) (level : 3 ≤ k) (oddD : Odd d) (smallD : d ≤ 1000)
    (oddT : Odd t) (multiple : e = k * d * t) {j : Nat} (member : j ∈ cofactorIndices d) :
    let x := indexedCofactor (53 ^ k) j
    let F := (primeForest primes oddS unitary).select nd (groupSelector x.primeFactorsList)
    let m := k * j.totient
    let V := (F.vertices.map successorVal).sum
    let B := (F.vertices.map successorBin).sum
    F.roots.prod = x ∧ F.vertices ≠ [] ∧ V < m ∧
      (m - V + 3 ≤ k → 53 ^ (m - V) < 2 ^ (B + halvingBit j)) := by
  intro x F m V B
  have deg := extraDegreeBound oddD (memIndex oddD member)
  have big : 3 ≤ 53 ^ k := Nat.le_trans (by decide : 3 ≤ 53 ^ 3)
    (Nat.pow_le_pow_right (by decide) level)
  have base : 53 ^ k % 4 = 1 := by rw [Nat.pow_mod, show 53 % 4 = 1 by decide, Nat.one_pow]
  obtain ⟨scaled, size⟩ := indexedRootSize big base deg.1
  have all := (cyclotomicGroupBounds nd primes oddS unitary binary (by omega : 0 < k)
    oddD oddT multiple).1
  have hx : x ∈ oddCofactors (53 ^ k) d := by
    rw [← indexedCofactors]
    exact List.mem_map_of_mem member
  have roots : F.roots.prod = x := all x hx
  have nonempty : F.vertices ≠ [] := by
    intro empty
    have nr : F.roots = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro q hq
      have hm := F.supplied.mem_iff.mpr (List.mem_append_left _ hq)
      simpa only [empty, List.not_mem_nil] using hm
    rw [nr, List.prod_nil] at roots
    omega
  have ordinary : ∀ p ∈ F.vertices, 3 ≤ p := by
    intro p hp
    have orig := (primeForest primes oddS unitary).selectSubset nd (groupSelector x.primeFactorsList) hp
    obtain ⟨prime, ne, _⟩ := primes p orig
    have lo := prime.two_le
    omega
  have actual := cyclotomicSectorDeficit F level deg.1 (deg.2.trans smallD)
    nonempty ordinary (h := halvingBit j) (by rw [roots]; exact scaled)
  exact ⟨roots, nonempty, actual⟩

end Erdos1052.SplitForestDyadic
