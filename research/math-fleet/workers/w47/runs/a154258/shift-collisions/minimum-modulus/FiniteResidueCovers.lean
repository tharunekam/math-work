import FiniteCoverCertificates

namespace A154258.FiniteResidueCovers

open scoped BigOperators
open FiniteCoverCertificates

variable {ι κ ν «λ» : Type*}

/-- Large residue classes use profiles. Every remaining class uses a free pair. -/
theorem coverable_of_finite_family [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ)
    (indices large : Finset ν) (family : ν → Finset ι) (choice : ν → κ)
    (large_subset : large ⊆ indices) (cardinality : indices.card ≤ budget)
    (covers : «universe» ⊆ indices.biUnion family)
    (small : ∀ index ∈ indices \ large, (family index).card ≤ 2)
    (permitted : ∀ index ∈ large, choice index ∈ allowed)
    (contains : ∀ index ∈ large, family index ⊆ mask (choice index))
    (distinct : Set.InjOn label (↑(large.image choice) : Set κ)) :
    Coverable mask label «universe» budget allowed := by
  let selected := large.image choice
  have selected_card : selected.card ≤ large.card := Finset.card_image_le
  have large_card : large.card ≤ indices.card := Finset.card_le_card large_subset
  have remaining_subset :
      «universe» \ selected.biUnion mask ⊆ (indices \ large).biUnion family := by
    intro point member
    obtain ⟨inside, outside⟩ := Finset.mem_sdiff.mp member
    obtain ⟨index, indexed, in_family⟩ := Finset.mem_biUnion.mp (covers inside)
    have excluded : index ∉ large := by
      intro in_large
      apply outside
      exact Finset.mem_biUnion.mpr
        ⟨choice index, Finset.mem_image.mpr ⟨index, in_large, rfl⟩,
          contains index in_large in_family⟩
    exact Finset.mem_biUnion.mpr
      ⟨index, Finset.mem_sdiff.mpr ⟨indexed, excluded⟩, in_family⟩
  have small_count : (indices \ large).card ≤ budget - selected.card := by
    rw [Finset.card_sdiff_of_subset large_subset]
    omega
  refine ⟨selected, ?_, selected_card.trans (large_card.trans cardinality), distinct, ?_⟩
  · intro index member
    obtain ⟨original, in_large, rfl⟩ := Finset.mem_image.mp member
    exact permitted original in_large
  · calc
      («universe» \ selected.biUnion mask).card ≤ ((indices \ large).biUnion family).card :=
        Finset.card_le_card remaining_subset
      _ ≤ ∑ index ∈ indices \ large, (family index).card := Finset.card_biUnion_le
      _ ≤ ∑ _index ∈ indices \ large, 2 :=
        Finset.sum_le_sum (fun index member => small index member)
      _ = 2 * (indices \ large).card := by simp [Nat.mul_comm]
      _ ≤ 2 * (budget - selected.card) := Nat.mul_le_mul_left 2 small_count

/-- Positive labels retain the prime identity. Equal large-prime masks may share one profile. -/
theorem prime_profile_labels_injective [DecidableEq κ]
    (label : κ → Int) (allowed : Finset κ) (large : Finset Nat) (choice : Nat → κ)
    (permitted : ∀ prime ∈ large, choice prime ∈ allowed)
    (positive : ∀ prime ∈ large, 0 ≤ label (choice prime) →
      label (choice prime) = (prime : Int))
    (negative : ∀ first ∈ allowed, ∀ second ∈ allowed,
      label first < 0 → label first = label second → first = second) :
    Set.InjOn label (↑(large.image choice) : Set κ) := by
  intro first first_member second second_member equal
  obtain ⟨p, p_member, rfl⟩ := Finset.mem_image.mp first_member
  obtain ⟨q, q_member, rfl⟩ := Finset.mem_image.mp second_member
  by_cases nonnegative : 0 ≤ label (choice p)
  · have q_nonnegative : 0 ≤ label (choice q) := by omega
    have p_label := positive p p_member nonnegative
    have q_label := positive q q_member q_nonnegative
    have same : p = q := by omega
    exact congrArg choice same
  · exact negative (choice p) (permitted p p_member)
      (choice q) (permitted q q_member) (by omega) equal

/-- The profile obstruction bounds every actual covering family satisfying the capture conditions. -/
theorem card_gt_of_profile_obstruction [DecidableEq ι] [DecidableEq κ] [DecidableEq ν]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ)
    (indices large : Finset ν) (family : ν → Finset ι) (choice : ν → κ)
    (obstruction : ¬ Coverable mask label «universe» budget allowed)
    (large_subset : large ⊆ indices)
    (covers : «universe» ⊆ indices.biUnion family)
    (small : ∀ index ∈ indices \ large, (family index).card ≤ 2)
    (permitted : ∀ index ∈ large, choice index ∈ allowed)
    (contains : ∀ index ∈ large, family index ⊆ mask (choice index))
    (distinct : Set.InjOn label (↑(large.image choice) : Set κ)) :
    budget < indices.card := by
  by_contra insufficient
  have cardinality : indices.card ≤ budget := by omega
  exact obstruction (coverable_of_finite_family mask label «universe» budget allowed
    indices large family choice large_subset cardinality covers small permitted contains distinct)

#print axioms coverable_of_finite_family
#print axioms prime_profile_labels_injective
#print axioms card_gt_of_profile_obstruction

end A154258.FiniteResidueCovers
