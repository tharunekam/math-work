import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

namespace A154258.FiniteCoverCertificates

open scoped BigOperators

variable {ι κ ℓ : Type*}
variable [DecidableEq ι] [DecidableEq κ] [DecidableEq ℓ]

/-- Each chosen profile uses one budget unit. Every unused unit may cover any two positions. -/
def Coverable (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ) : Prop :=
  ∃ selected : Finset κ,
    selected ⊆ allowed ∧
    selected.card ≤ budget ∧
    Set.InjOn label (↑selected : Set κ) ∧
    (ground \ selected.biUnion mask).card ≤ 2 * (budget - selected.card)

theorem coverable_of_small (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ)
    (small : ground.card ≤ 2 * budget) :
    Coverable mask label ground budget allowed := by
  refine ⟨∅, Finset.empty_subset _, by simp, ?_, ?_⟩
  · intro a member
    exact False.elim (Finset.notMem_empty a member)
  · simpa using small

theorem card_le_uncovered_add_capacity (mask : κ → Finset ι)
    (ground : Finset ι) (selected : Finset κ) :
    ground.card ≤ (ground \ selected.biUnion mask).card +
      ∑ choice ∈ selected, (ground ∩ mask choice).card := by
  have distribution :
      ground ∩ selected.biUnion mask =
        selected.biUnion (fun choice => ground ∩ mask choice) := by
    ext point
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    aesop
  calc
    ground.card = (ground \ selected.biUnion mask).card +
        (ground ∩ selected.biUnion mask).card :=
      (Finset.card_sdiff_add_card_inter ground (selected.biUnion mask)).symm
    _ = (ground \ selected.biUnion mask).card +
        (selected.biUnion (fun choice => ground ∩ mask choice)).card := by
      rw [distribution]
    _ ≤ (ground \ selected.biUnion mask).card +
        ∑ choice ∈ selected, (ground ∩ mask choice).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _

/-- A threshold plus nonnegative label weights bounds every admissible selection. -/
theorem capacity_upper_bound (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : ℓ → Nat)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      (ground ∩ mask choice).card ≤ threshold + weight (label choice))
    (cover : Coverable mask label ground budget allowed) :
    ground.card ≤ threshold * budget +
      ∑ color ∈ allowed.image label, weight color := by
  obtain ⟨selected, subset, cardinality, distinct, remainder⟩ := cover
  have weight_sum :
      (∑ choice ∈ selected, weight (label choice)) ≤
        ∑ color ∈ allowed.image label, weight color := by
    calc
      (∑ choice ∈ selected, weight (label choice)) =
          ∑ color ∈ selected.image label, weight color :=
        (Finset.sum_image distinct).symm
      _ ≤ ∑ color ∈ allowed.image label, weight color :=
        Finset.sum_le_sum_of_subset (Finset.image_subset_image subset)
  have capacity_sum :
      (∑ choice ∈ selected, (ground ∩ mask choice).card) ≤
        selected.card * threshold + ∑ color ∈ allowed.image label, weight color := by
    calc
      (∑ choice ∈ selected, (ground ∩ mask choice).card) ≤
          ∑ choice ∈ selected, (threshold + weight (label choice)) :=
        Finset.sum_le_sum (fun choice member => capacities choice (subset member))
      _ = selected.card * threshold +
          ∑ choice ∈ selected, weight (label choice) := by
        simp [Finset.sum_add_distrib]
      _ ≤ selected.card * threshold +
          ∑ color ∈ allowed.image label, weight color :=
        Nat.add_le_add_left weight_sum _
  have pair_bound : 2 * (budget - selected.card) ≤
      threshold * (budget - selected.card) :=
    Nat.mul_le_mul_right _ pairs
  have total_budget :
      threshold * (budget - selected.card) + selected.card * threshold =
        threshold * budget := by
    calc
      threshold * (budget - selected.card) + selected.card * threshold =
          threshold * ((budget - selected.card) + selected.card) := by ring
      _ = threshold * budget := by rw [Nat.sub_add_cancel cardinality]
  calc
    ground.card ≤ (ground \ selected.biUnion mask).card +
        ∑ choice ∈ selected, (ground ∩ mask choice).card :=
      card_le_uncovered_add_capacity mask ground selected
    _ ≤ 2 * (budget - selected.card) +
        (selected.card * threshold + ∑ color ∈ allowed.image label, weight color) :=
      Nat.add_le_add remainder capacity_sum
    _ ≤ threshold * (budget - selected.card) +
        (selected.card * threshold + ∑ color ∈ allowed.image label, weight color) :=
      Nat.add_le_add_right pair_bound _
    _ = threshold * budget + ∑ color ∈ allowed.image label, weight color := by
      rw [← Nat.add_assoc, total_budget]

theorem noCover_of_capacity (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : ℓ → Nat)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      (ground ∩ mask choice).card ≤ threshold + weight (label choice))
    (short : threshold * budget + ∑ color ∈ allowed.image label, weight color <
      ground.card) :
    ¬ Coverable mask label ground budget allowed := by
  intro cover
  exact (not_lt_of_ge (capacity_upper_bound mask label ground budget allowed
    threshold weight pairs capacities cover)) short

/-- A small declared support bounds the total weight without enumerating every live label. -/
theorem capacity_upper_bound_of_support (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : ℓ → Nat) (support : Finset ℓ)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      (ground ∩ mask choice).card ≤ threshold + weight (label choice))
    (supported : ∀ color, weight color ≠ 0 → color ∈ support)
    (cover : Coverable mask label ground budget allowed) :
    ground.card ≤ threshold * budget + ∑ color ∈ support, weight color := by
  have weight_bound :
      (∑ color ∈ allowed.image label, weight color) ≤
        ∑ color ∈ support, weight color :=
    Finset.sum_le_sum_of_ne_zero (fun color _ nonzero => supported color nonzero)
  exact (capacity_upper_bound mask label ground budget allowed threshold weight
    pairs capacities cover).trans (Nat.add_le_add_left weight_bound _)

theorem noCover_of_supported_capacity (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : ℓ → Nat) (support : Finset ℓ)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      (ground ∩ mask choice).card ≤ threshold + weight (label choice))
    (supported : ∀ color, weight color ≠ 0 → color ∈ support)
    (short : threshold * budget + ∑ color ∈ support, weight color < ground.card) :
    ¬ Coverable mask label ground budget allowed := by
  intro cover
  exact (not_lt_of_ge (capacity_upper_bound_of_support mask label ground budget
    allowed threshold weight support pairs capacities supported cover)) short

/-- Branch on one profile while enforcing its unique label in the inclusion branch. -/
theorem coverable_branch (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ) (choice : κ)
    (cover : Coverable mask label ground budget allowed) :
    Coverable mask label (ground \ mask choice) (budget - 1)
      (allowed.filter (fun other => label other ≠ label choice)) ∨
    Coverable mask label ground budget (allowed.erase choice) := by
  obtain ⟨selected, subset, cardinality, distinct, remainder⟩ := cover
  by_cases chosen : choice ∈ selected
  · left
    have erased_card : (selected.erase choice).card + 1 = selected.card :=
      Finset.card_erase_add_one chosen
    have same_remainder :
        (ground \ mask choice) \ (selected.erase choice).biUnion mask =
          ground \ selected.biUnion mask := by
      ext point
      simp only [Finset.mem_sdiff, Finset.mem_biUnion, Finset.mem_erase]
      constructor
      · rintro ⟨⟨member, avoids_choice⟩, avoids_rest⟩
        refine ⟨member, ?_⟩
        rintro ⟨other, selected_other, covered⟩
        by_cases equal : other = choice
        · exact avoids_choice (equal ▸ covered)
        · exact avoids_rest ⟨other, ⟨equal, selected_other⟩, covered⟩
      · rintro ⟨member, avoids_all⟩
        refine ⟨⟨member, fun covered => avoids_all ⟨choice, chosen, covered⟩⟩, ?_⟩
        rintro ⟨other, ⟨_, selected_other⟩, covered⟩
        exact avoids_all ⟨other, selected_other, covered⟩
    refine ⟨selected.erase choice, ?_, by omega, ?_, ?_⟩
    · intro other member
      obtain ⟨different, selected_other⟩ := Finset.mem_erase.mp member
      refine Finset.mem_filter.mpr ⟨subset selected_other, ?_⟩
      intro equal_label
      exact different (distinct selected_other chosen equal_label)
    · intro first first_member second second_member equal_label
      exact distinct (Finset.mem_of_mem_erase first_member)
        (Finset.mem_of_mem_erase second_member) equal_label
    · have remaining_budget :
          budget - 1 - (selected.erase choice).card = budget - selected.card := by
        omega
      rw [same_remainder, remaining_budget]
      exact remainder
  · right
    refine ⟨selected, ?_, cardinality, distinct, remainder⟩
    intro other member
    refine Finset.mem_erase.mpr ⟨?_, subset member⟩
    intro equal
    exact chosen (equal ▸ member)

theorem noCover_of_branch (mask : κ → Finset ι) (label : κ → ℓ)
    (ground : Finset ι) (budget : Nat) (allowed : Finset κ) (choice : κ)
    (included : ¬ Coverable mask label (ground \ mask choice) (budget - 1)
      (allowed.filter (fun other => label other ≠ label choice)))
    (excluded : ¬ Coverable mask label ground budget (allowed.erase choice)) :
    ¬ Coverable mask label ground budget allowed := by
  intro cover
  exact (coverable_branch mask label ground budget allowed choice cover).elim
    included excluded

/-- A certificate contains only independently checkable capacity inequalities and binary branches. -/
inductive Certificate (mask : κ → Finset ι) (label : κ → ℓ) :
    Finset ι → Nat → Finset κ → Prop
  | capacity {ground : Finset ι} {budget : Nat} {allowed : Finset κ}
      (threshold : Nat) (weight : ℓ → Nat)
      (pairs : 2 ≤ threshold)
      (capacities : ∀ choice ∈ allowed,
        (ground ∩ mask choice).card ≤ threshold + weight (label choice))
      (short : threshold * budget + ∑ color ∈ allowed.image label, weight color <
        ground.card) :
      Certificate mask label ground budget allowed
  | branch {ground : Finset ι} {budget : Nat} {allowed : Finset κ} (choice : κ)
      (included : Certificate mask label (ground \ mask choice) (budget - 1)
        (allowed.filter (fun other => label other ≠ label choice)))
      (excluded : Certificate mask label ground budget (allowed.erase choice)) :
      Certificate mask label ground budget allowed

theorem Certificate.sound (mask : κ → Finset ι) (label : κ → ℓ)
    {ground : Finset ι} {budget : Nat} {allowed : Finset κ}
    (certificate : Certificate mask label ground budget allowed) :
    ¬ Coverable mask label ground budget allowed := by
  induction certificate with
  | capacity threshold weight pairs capacities short =>
      exact noCover_of_capacity mask label _ _ _ threshold weight pairs capacities short
  | branch choice _ _ included excluded =>
      exact noCover_of_branch mask label _ _ _ choice included excluded

#print axioms coverable_of_small
#print axioms card_le_uncovered_add_capacity
#print axioms capacity_upper_bound
#print axioms noCover_of_capacity
#print axioms coverable_branch
#print axioms noCover_of_branch
#print axioms Certificate.sound
#print axioms capacity_upper_bound_of_support
#print axioms noCover_of_supported_capacity

end A154258.FiniteCoverCertificates
