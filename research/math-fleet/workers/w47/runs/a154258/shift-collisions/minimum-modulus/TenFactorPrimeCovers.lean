import TenFactorLargePrimes
import TenFactorSmallPrimes
import TenFactorLabelRules
import TenFactorCertificate034

namespace A154258.TenFactorPrimeCovers

open TenFactorSampleValues TenFactorCertificate FiniteResidueCovers

set_option maxRecDepth 65000
set_option maxHeartbeats 0

def residueClass (prime residue : Nat) : Finset Nat :=
  (Finset.range 255).filter (fun index => values index % prime = residue)

/-- Every large odd-prime class equals an original profile with its prescribed label. -/
theorem large_class_captured (prime : Nat) (is_prime : prime.Prime)
    (odd_prime : 2 < prime) (residue : Nat)
    (large : 2 < (residueClass prime residue).card) :
    ∃ choice ∈ Finset.range 5148,
      (labels choice < 0 ∨ labels choice = (prime : Int)) ∧
      residueClass prime residue = masks choice := by
  by_cases small : prime < 3000
  · obtain ⟨choice, permitted, correct_label, exact_mask⟩ :=
      TenFactorSmallPrimes.captured prime is_prime odd_prime small residue large
    exact ⟨choice, permitted, Or.inr correct_label, exact_mask⟩
  · have lower : 3000 ≤ prime := by omega
    obtain ⟨choice, permitted, negative, exact_mask⟩ :=
      TenFactorLargePrimes.captured prime is_prime lower residue large
    exact ⟨choice, permitted, Or.inl negative, exact_mask⟩

/-- Every odd-prime class either occupies at most two sample indices or has an exact profile. -/
theorem profile_or_pair (prime : Nat) (is_prime : prime.Prime)
    (odd_prime : 2 < prime) (residue : Nat) :
    (residueClass prime residue).card ≤ 2 ∨
      ∃ choice ∈ Finset.range 5148,
        (labels choice < 0 ∨ labels choice = (prime : Int)) ∧
        residueClass prime residue = masks choice := by
  by_cases large : 2 < (residueClass prime residue).card
  · exact Or.inr (large_class_captured prime is_prime odd_prime residue large)
  · exact Or.inl (by omega)

/-- Ten distinct odd primes are necessary to cover the sample with one residue class each. -/
theorem ten_primes_required
    (primes : Finset Nat) (residue : Nat → Nat)
    (prime_conditions : ∀ prime ∈ primes, prime.Prime ∧ 2 < prime)
    (covers : Finset.range 255 ⊆
      primes.biUnion (fun prime => residueClass prime (residue prime))) :
    10 ≤ primes.card := by
  classical
  let family := fun prime => residueClass prime (residue prime)
  let large := primes.filter (fun prime => 2 < (family prime).card)
  have large_subset : large ⊆ primes := Finset.filter_subset _ _
  have choices : ∀ prime : Nat, ∃ choice : Nat, prime ∈ large →
      choice ∈ Finset.range 5148 ∧
      (labels choice < 0 ∨ labels choice = (prime : Int)) ∧
      family prime = masks choice := by
    intro prime
    by_cases member : prime ∈ large
    · obtain ⟨in_primes, large_class⟩ := Finset.mem_filter.mp member
      have conditions := prime_conditions prime in_primes
      obtain ⟨choice, permitted, label, exact_mask⟩ :=
        large_class_captured prime conditions.1 conditions.2 (residue prime) large_class
      exact ⟨choice, fun _ => ⟨permitted, label, exact_mask⟩⟩
    · exact ⟨0, fun impossible => False.elim (member impossible)⟩
  choose choice choice_properties using choices
  have permitted : ∀ prime ∈ large, choice prime ∈ Finset.range 5148 :=
    fun prime member => (choice_properties prime member).1
  have positive : ∀ prime ∈ large, 0 ≤ labels (choice prime) →
      labels (choice prime) = (prime : Int) := by
    intro prime member nonnegative
    rcases (choice_properties prime member).2.1 with negative | exact_label
    · omega
    · exact exact_label
  have distinct : Set.InjOn labels (↑(large.image choice) : Set Nat) :=
    prime_profile_labels_injective labels (Finset.range 5148) large choice
      permitted positive negative_label_unique
  have small : ∀ prime ∈ primes \ large, (family prime).card ≤ 2 := by
    intro prime member
    obtain ⟨in_primes, outside⟩ := Finset.mem_sdiff.mp member
    by_contra greater
    have large_class : 2 < (family prime).card := by omega
    exact outside (Finset.mem_filter.mpr ⟨in_primes, large_class⟩)
  have contains : ∀ prime ∈ large, family prime ⊆ masks (choice prime) := by
    intro prime member
    exact Finset.subset_of_eq (choice_properties prime member).2.2
  have bound : 9 < primes.card :=
    card_gt_of_profile_obstruction masks labels (Finset.range 255) 9
      (Finset.range 5148) primes large family choice nine_choices_impossible
      large_subset covers small permitted contains distinct
  omega

#print axioms large_class_captured
#print axioms profile_or_pair
#print axioms ten_primes_required

end A154258.TenFactorPrimeCovers
