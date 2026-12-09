import SparseSideWindows

namespace WilsonCRT
open Finset

/-- Every certified row encodes a complete numerical bound on the distinct
prime divisors of its first coordinate. The finite coverage condition selects
both immediate neighbours of each possible odd side. -/
theorem two_neighbour_cutoffs (C : Finset (ℕ × ℕ × ℕ × ℕ)) (X : Finset ℕ) (k : ℕ)
    (valid : ∀ c ∈ C, c.1 = c.2.1 * c.2.2.1 ∧ 0 < c.2.1 ∧ 0 < c.2.2.1 ∧
      ((range (c.2.2.2+1)).filter (fun p => p.Prime ∧ p ∣ c.2.2.1)) = ∅ ∧
      c.2.2.1 < (c.2.2.2+1)^(k-c.2.1.primeFactors.card))
    (cover : ∀ x ∈ X, (∃ c ∈ C, c.1 = x-1) ∧ (∃ c ∈ C, c.1 = x+1))
    {x : ℕ} (member : x ∈ X) :
    (x-1).primeFactors.card < k ∧ (x+1).primeFactors.card < k := by
  have result (y : ℕ) (hit : ∃ c ∈ C, c.1 = y) : y.primeFactors.card < k := by
    obtain ⟨c,hc,rfl⟩ := hit
    obtain ⟨value,left,right,none,small⟩ := valid c hc
    exact factor_count_of_cutoff value left right none small
  exact ⟨result _ (cover x member).1,result _ (cover x member).2⟩

theorem prime_factor_card_of_double_odd {x : ℕ} (odd : x%2 = 1) :
    (2*x).primeFactors.card = x.primeFactors.card+1 := by
  have pos : x ≠ 0 := by omega
  have missing : 2 ∉ x.primeFactors := by
    intro h
    have div := (Nat.mem_primeFactors.mp h).2.1
    omega
  rw [Nat.primeFactors_mul (by decide : (2:ℕ) ≠ 0) pos,Nat.prime_two.primeFactors]
  simpa only [Finset.singleton_union] using Finset.card_insert_of_notMem missing

theorem odd_side_primorial_bound {k t H x : ℕ} (odd : x%2 = 1) (within : x ≤ H)
    (size : ((range (t+1)).filter Nat.Prime).card = k+2)
    (big : 2*H < ∏ p ∈ (range (t+1)).filter Nat.Prime,p) :
    x.primeFactors.card ≤ k := by
  by_contra! many
  have twice := prime_factor_card_of_double_odd odd
  obtain ⟨S,sub,card⟩ := Finset.exists_subset_card_eq (show k+2 ≤ (2*x).primeFactors.card by omega)
  have prime (p : ℕ) (hp : p ∈ S) : p.Prime := (Nat.mem_primeFactors.mp (sub hp)).1
  have low := prime_prefix_le t S (size.trans card.symm) prime
  have div := (Finset.prod_dvd_prod_of_subset S _ id sub).trans (2*x).prod_primeFactors_dvd
  have bound := Nat.le_of_dvd (by omega : 0 < 2*x) div
  omega

#print axioms two_neighbour_cutoffs
#print axioms odd_side_primorial_bound
end WilsonCRT
