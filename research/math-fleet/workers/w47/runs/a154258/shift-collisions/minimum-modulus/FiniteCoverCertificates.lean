import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

namespace A154258.FiniteCoverCertificates

open scoped BigOperators

variable {ι κ «λ» : Type*}

/-- Each chosen profile uses one budget unit. Every unused unit may cover any two positions. -/
def Coverable [DecidableEq ι]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ) : Prop :=
  ∃ selected : Finset κ,
    selected ⊆ allowed ∧
    selected.card ≤ budget ∧
    Set.InjOn label (↑selected : Set κ) ∧
    («universe» \ selected.biUnion mask).card ≤ 2 * (budget - selected.card)

theorem coverable_of_small [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ)
    (small : «universe».card ≤ 2 * budget) :
    Coverable mask label «universe» budget allowed := by
  refine ⟨∅, Finset.empty_subset _, by simp, ?_, ?_⟩
  · intro a member
    exact False.elim (Finset.notMem_empty a member)
  · simpa using small

theorem card_le_uncovered_add_capacity [DecidableEq ι] [DecidableEq κ]
    (mask : κ → Finset ι)
    («universe» : Finset ι) (selected : Finset κ) :
    «universe».card ≤ («universe» \ selected.biUnion mask).card +
      ∑ choice ∈ selected, («universe» ∩ mask choice).card := by
  have distribution :
      «universe» ∩ selected.biUnion mask =
        selected.biUnion (fun choice => «universe» ∩ mask choice) := by
    ext point
    simp only [Finset.mem_inter, Finset.mem_biUnion]
    aesop
  calc
    «universe».card = («universe» \ selected.biUnion mask).card +
        («universe» ∩ selected.biUnion mask).card :=
      (Finset.card_sdiff_add_card_inter «universe» (selected.biUnion mask)).symm
    _ = («universe» \ selected.biUnion mask).card +
        (selected.biUnion (fun choice => «universe» ∩ mask choice)).card := by
      rw [distribution]
    _ ≤ («universe» \ selected.biUnion mask).card +
        ∑ choice ∈ selected, («universe» ∩ mask choice).card :=
      Nat.add_le_add_left Finset.card_biUnion_le _

/-- A threshold plus nonnegative label weights bounds every admissible selection. -/
theorem capacity_upper_bound [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : «λ» → Nat)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      («universe» ∩ mask choice).card ≤ threshold + weight (label choice))
    (cover : Coverable mask label «universe» budget allowed) :
    «universe».card ≤ threshold * budget +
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
      (∑ choice ∈ selected, («universe» ∩ mask choice).card) ≤
        selected.card * threshold + ∑ color ∈ allowed.image label, weight color := by
    calc
      (∑ choice ∈ selected, («universe» ∩ mask choice).card) ≤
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
    «universe».card ≤ («universe» \ selected.biUnion mask).card +
        ∑ choice ∈ selected, («universe» ∩ mask choice).card :=
      card_le_uncovered_add_capacity mask «universe» selected
    _ ≤ 2 * (budget - selected.card) +
        (selected.card * threshold + ∑ color ∈ allowed.image label, weight color) :=
      Nat.add_le_add remainder capacity_sum
    _ ≤ threshold * (budget - selected.card) +
        (selected.card * threshold + ∑ color ∈ allowed.image label, weight color) :=
      Nat.add_le_add_right pair_bound _
    _ = threshold * budget + ∑ color ∈ allowed.image label, weight color := by
      rw [← Nat.add_assoc, total_budget]

theorem noCover_of_capacity [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : «λ» → Nat)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      («universe» ∩ mask choice).card ≤ threshold + weight (label choice))
    (short : threshold * budget + ∑ color ∈ allowed.image label, weight color <
      «universe».card) :
    ¬ Coverable mask label «universe» budget allowed := by
  intro cover
  exact (not_lt_of_ge (capacity_upper_bound mask label «universe» budget allowed
    threshold weight pairs capacities cover)) short

/-- A small declared support bounds the total weight without enumerating every live label. -/
theorem capacity_upper_bound_of_support [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : «λ» → Nat) (support : Finset «λ»)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      («universe» ∩ mask choice).card ≤ threshold + weight (label choice))
    (supported : ∀ color, weight color ≠ 0 → color ∈ support)
    (cover : Coverable mask label «universe» budget allowed) :
    «universe».card ≤ threshold * budget + ∑ color ∈ support, weight color := by
  have weight_bound :
      (∑ color ∈ allowed.image label, weight color) ≤
        ∑ color ∈ support, weight color :=
    Finset.sum_le_sum_of_ne_zero (fun color _ nonzero => supported color nonzero)
  exact (capacity_upper_bound mask label «universe» budget allowed threshold weight
    pairs capacities cover).trans (Nat.add_le_add_left weight_bound _)

theorem noCover_of_supported_capacity [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ)
    (threshold : Nat) (weight : «λ» → Nat) (support : Finset «λ»)
    (pairs : 2 ≤ threshold)
    (capacities : ∀ choice ∈ allowed,
      («universe» ∩ mask choice).card ≤ threshold + weight (label choice))
    (supported : ∀ color, weight color ≠ 0 → color ∈ support)
    (short : threshold * budget + ∑ color ∈ support, weight color < «universe».card) :
    ¬ Coverable mask label «universe» budget allowed := by
  intro cover
  exact (not_lt_of_ge (capacity_upper_bound_of_support mask label «universe» budget
    allowed threshold weight support pairs capacities supported cover)) short

/-- Branch on one profile while enforcing its unique label in the inclusion branch. -/
theorem coverable_branch [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ) (choice : κ)
    (cover : Coverable mask label «universe» budget allowed) :
    Coverable mask label («universe» \ mask choice) (budget - 1)
      (allowed.filter (fun other => label other ≠ label choice)) ∨
    Coverable mask label «universe» budget (allowed.erase choice) := by
  obtain ⟨selected, subset, cardinality, distinct, remainder⟩ := cover
  by_cases chosen : choice ∈ selected
  · left
    have erased_card : (selected.erase choice).card + 1 = selected.card :=
      Finset.card_erase_add_one chosen
    have same_remainder :
        («universe» \ mask choice) \ (selected.erase choice).biUnion mask =
          «universe» \ selected.biUnion mask := by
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

theorem noCover_of_branch [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    («universe» : Finset ι) (budget : Nat) (allowed : Finset κ) (choice : κ)
    (included : ¬ Coverable mask label («universe» \ mask choice) (budget - 1)
      (allowed.filter (fun other => label other ≠ label choice)))
    (excluded : ¬ Coverable mask label «universe» budget (allowed.erase choice)) :
    ¬ Coverable mask label «universe» budget allowed := by
  intro cover
  exact (coverable_branch mask label «universe» budget allowed choice cover).elim
    included excluded

/-- A certificate contains only independently checkable capacity inequalities and binary branches. -/
inductive Certificate [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ») :
    Finset ι → Nat → Finset κ → Prop
  | capacity {«universe» : Finset ι} {budget : Nat} {allowed : Finset κ}
      (threshold : Nat) (weight : «λ» → Nat)
      (pairs : 2 ≤ threshold)
      (capacities : ∀ choice ∈ allowed,
        («universe» ∩ mask choice).card ≤ threshold + weight (label choice))
      (short : threshold * budget + ∑ color ∈ allowed.image label, weight color <
        «universe».card) :
      Certificate mask label «universe» budget allowed
  | branch {«universe» : Finset ι} {budget : Nat} {allowed : Finset κ} (choice : κ)
      (included : Certificate mask label («universe» \ mask choice) (budget - 1)
        (allowed.filter (fun other => label other ≠ label choice)))
      (excluded : Certificate mask label «universe» budget (allowed.erase choice)) :
      Certificate mask label «universe» budget allowed

theorem Certificate.sound [DecidableEq ι] [DecidableEq κ] [DecidableEq «λ»]
    (mask : κ → Finset ι) (label : κ → «λ»)
    {«universe» : Finset ι} {budget : Nat} {allowed : Finset κ}
    (certificate : Certificate mask label «universe» budget allowed) :
    ¬ Coverable mask label «universe» budget allowed := by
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
