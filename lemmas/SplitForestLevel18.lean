import SplitForestRootFactors
import SplitForestUnitary
import SeedCofactorRoots
import SeedParities
import FourFactors

namespace Erdos1052.SplitForestDyadic

/-- Ordinary prime divisors, with 2 and the exceptional prime 53 omitted. -/
noncomputable def ordinaryPrimes (n : Nat) : List Nat :=
  ((n.primeFactors.erase 2).erase 53).toList

/-- All ordinary descendants of the actual prime divisors of M supplied
by the special components of n, counted once each as vertices of n. -/
noncomputable def cofactorDescendants (n M : Nat) : List Nat := by
  classical
  let S := ordinaryPrimes n
  let roots := (ordinaryParts (2 ^ n.factorization 2 + 1) ++
    ordinaryParts (53 ^ n.factorization 53 + 1)).filter fun p => decide (p ∈ M.primeFactorsList)
  exact S.filter fun q => decide (Reached S roots (fun p => ordinaryParts (p + 1)) q)

/-- Odd multiples of m keep 53^m+1 as a divisor of the 53-component.
This is the elementary exponent lemma used in FourOrdinarySeeds.at_level. -/
private theorem atLevel {e m : Nat} (level : e % (2 * m) = m) : 53 ^ m + 1 ∣ 53 ^ e + 1 := by
  have he : e = m * (2 * (e / (2 * m)) + 1) := by
    have div := Nat.div_add_mod e (2 * m)
    rw [level] at div
    calc
      e = 2 * m * (e / (2 * m)) + m := div.symm
      _ = _ := by ring
  have odd : Odd (2 * (e / (2 * m)) + 1) := ⟨_, rfl⟩
  have p := Odd.nat_add_dvd_pow_add_pow (53 ^ m) 1 odd
  rwa [one_pow, ← pow_mul, ← he] at p

set_option exponentiation.threshold 800000 in
/-- The level-18 triple sector of the original unitary-perfect problem.
The input contains neither forests nor a product identity; both are derived
from the integer. The last conclusion bounds the original 2-adic valuation. -/
theorem level18Triple {n : Nat} (perfect : Erdos1052.IsUnitaryPerfect n)
    (unique : ∀ p : Nat, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53)
    (level : n.factorization 53 % (2 * 786432) = 786432)
    (aMod : padicValNat 2 n % 4 = 2) (three : 3 ∣ padicValNat 2 n) :
    let U := cofactorDescendants n SeedResidues.pure
    let W := cofactorDescendants n SeedResidues.triple
    let V := (U.map (fun p => (p + 1).factorization 53)).sum +
      (W.map (fun p => (p + 1).factorization 53)).sum
    let B := (U.map (fun p => (p + 1).factorization 2)).sum +
      (W.map (fun p => (p + 1).factorization 2)).sum
    V + 250 ≤ 786432 ∧ n.factorization 53 - 786432 + 250 ≤ n.factorization 53 - V ∧
      1431 ≤ B ∧ 1446 ≤ padicValNat 2 n := by
  classical
  let S := ordinaryPrimes n
  have nd : S.Nodup := Finset.nodup_toList _
  have cover : S.toFinset = (n.primeFactors.erase 2).erase 53 := Finset.toList_toFinset _
  have prime : ∀ p ∈ S, p.Prime ∧ p ≠ 2 ∧ p ≠ 53 := by
    intro p hp
    have h : p ∈ (n.primeFactors.erase 2).erase 53 := by
      rw [← cover]; exact List.mem_toFinset.mpr hp
    rcases Finset.mem_erase.mp h with ⟨a, h⟩
    rcases Finset.mem_erase.mp h with ⟨b, h⟩
    exact ⟨Nat.prime_of_mem_primeFactors h, b, a⟩
  have odd : ∀ p ∈ S, p % 2 = 1 := fun p hp =>
    (prime p hp).1.eq_two_or_odd.resolve_left (prime p hp).2.1
  have unit := unitaryOrdinaryProduct perfect unique nd cover
  have at2 := Nat.factorization_def n Nat.prime_two
  have am : n.factorization 2 % 4 = 2 := by simpa only [at2] using aMod
  have at3 : 3 ∣ n.factorization 2 := by simpa only [at2] using three
  have pureLevel : n.factorization 53 % (2 * 262144) = 262144 := by
    calc
      _ = n.factorization 53 % (2 * 786432) % (2 * 262144) :=
        (Nat.mod_mod_of_dvd _ (by decide : 2 * 262144 ∣ 2 * 786432)).symm
      _ = 262144 := by rw [level]
  have dN := SeedCofactorRoots.pure_dvd.trans (atLevel (m := 262144) (e := n.factorization 53) pureLevel)
  have dC := SeedCofactorRoots.triple_dvd.trans (atLevel (m := 786432) (e := n.factorization 53) level)
  obtain ⟨n2,n53⟩ := SeedParities.pure_ordinary
  obtain ⟨c2,c53⟩ := SeedParities.triple_ordinary
  have split := compositeFrom1747 nd prime odd unit am at3 dC c2 c53 SeedResidues.triple_next
  have aBig : 53 ≤ SeedResidues.base := Nat.pow_le_pow_right (n := 53) (i := 1) (by decide)
    (by decide : 1 ≤ 2 ^ 18)
  have cBig : 1 < SeedResidues.triple := by
    have pos : 0 < SeedResidues.base * (SeedResidues.base - 1) := Nat.mul_pos (by omega) (by omega)
    unfold SeedResidues.triple
    omega
  have form : SeedResidues.triple = (53 ^ (2 ^ 18)) ^ 2 - 53 ^ (2 ^ 18) + 1 := by
    change SeedResidues.base * (SeedResidues.base - 1) + 1 = SeedResidues.base ^ 2 - SeedResidues.base + 1
    rw [Nat.mul_sub, Nat.mul_one, Nat.pow_two]
  have ambient : 3 * 2 ^ 18 ≤ n.factorization 53 := by
    change 786432 ≤ n.factorization 53
    rw [← level]
    exact Nat.mod_le _ _
  have result := primeFactorBound (k := 2 ^ 18) nd prime odd unit (by decide) ambient am at3
    SeedResidues.pure_even form dN dC n2 n53 c2 c53 (fun _ => FourFactors.common_divisor_eq_one)
    cBig split
  have vertices (M : Nat) :
      ((primeForest prime odd unit).select nd (fun p => decide (p ∈ M.primeFactorsList))).vertices =
        cofactorDescendants n M := by
    first
    | rfl
    | unfold cofactorDescendants OrdinaryForest.select primeForest
      apply List.filter_congr
      intro p _
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      first
      | rfl
      | congr 2 <;> first | rfl | apply List.filter_congr; intros; simp only [decide_eq_decide]
  change _ ∧ _ ∧ _ ∧ _ at result ⊢
  simpa only [vertices, show 3 * 2 ^ 18 = 786432 by decide,
    ← successorVal_eq, ← successorBin_eq, ← at2] using result

end Erdos1052.SplitForestDyadic
