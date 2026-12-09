import FiniteCoverCertificates
import Mathlib.Data.Nat.Bitwise

namespace A154258.FiniteCoverBitsets

open scoped BigOperators
open FiniteCoverCertificates

/-- A bounded natural-number bitset interpreted as a finite set of positions. -/
def positions (width bits : Nat) : Finset Nat :=
  (Finset.range width).filter (fun index => bits.testBit index = true)

theorem mem_positions (width bits index : Nat) :
    index ∈ positions width bits ↔ index < width ∧ bits.testBit index = true := by
  simp [positions]

theorem positions_difference (width first second : Nat) :
    positions width (Nat.ldiff first second) =
      positions width first \ positions width second := by
  ext index
  by_cases within : index < width
  · cases first_bit : first.testBit index <;>
      cases second_bit : second.testBit index <;>
      simp [positions, within, Nat.testBit_ldiff, first_bit, second_bit]
  · simp [positions, within]

/-- Counting in a sparse profile uses its entries and a direct bit membership test. -/
def countIn (bits : Nat) (mask : Finset Nat) : Nat :=
  (mask.filter (fun index => bits.testBit index = true)).card

theorem countIn_le_card (bits : Nat) (mask : Finset Nat) :
    countIn bits mask ≤ mask.card :=
  Finset.card_le_card (Finset.filter_subset _ _)

theorem card_positions_inter (width bits : Nat) (mask : Finset Nat)
    (bounded : mask ⊆ Finset.range width) :
    (positions width bits ∩ mask).card = countIn bits mask := by
  have equality :
      positions width bits ∩ mask =
        mask.filter (fun index => bits.testBit index = true) := by
    ext index
    simp only [Finset.mem_inter, mem_positions, Finset.mem_filter]
    constructor
    · rintro ⟨⟨_, bit⟩, member⟩
      exact ⟨member, bit⟩
    · rintro ⟨member, bit⟩
      exact ⟨⟨Finset.mem_range.mp (bounded member), bit⟩, member⟩
  exact congrArg Finset.card equality

/-- A finite nonnegative label-weight table. Repeated labels add their weights. -/
def finiteWeight : List (Int × Nat) → Int → Nat
  | [], _ => 0
  | (label, value) :: rest, color =>
      (if color = label then value else 0) + finiteWeight rest color

private theorem finiteWeight_zero (entries : List (Int × Nat)) (color : Int)
    (outside : color ∉ (entries.map Prod.fst).toFinset) :
    finiteWeight entries color = 0 := by
  induction entries generalizing color with
  | nil => rfl
  | cons entry rest ih =>
      obtain ⟨label, value⟩ := entry
      simp only [List.map_cons, List.toFinset_cons, Finset.mem_insert, not_or] at outside
      simp only [finiteWeight, if_neg outside.1, zero_add]
      exact ih color outside.2

theorem finiteWeight_supported (entries : List (Int × Nat)) (color : Int)
    (nonzero : finiteWeight entries color ≠ 0) :
    color ∈ (entries.map Prod.fst).toFinset := by
  by_contra outside
  exact nonzero (finiteWeight_zero entries color outside)

def capacityCheck (choiceCount universeBits allowedBits : Nat)
    (masks : Nat → Finset Nat) (label : Nat → Int)
    (threshold : Nat) (weights : List (Int × Nat)) : Bool :=
  (List.range choiceCount).all (fun choice =>
    !(allowedBits.testBit choice) ||
      (decide ((masks choice).card ≤ threshold + finiteWeight weights (label choice)) ||
        decide (countIn universeBits (masks choice) ≤
          threshold + finiteWeight weights (label choice))))

theorem checked_capacities (pointCount choiceCount universeBits allowedBits : Nat)
    (masks : Nat → Finset Nat) (label : Nat → Int)
    (threshold : Nat) (weights : List (Int × Nat))
    (bounded : ∀ choice < choiceCount, masks choice ⊆ Finset.range pointCount)
    (checked : capacityCheck choiceCount universeBits allowedBits masks label
      threshold weights = true) :
    ∀ choice ∈ positions choiceCount allowedBits,
      (positions pointCount universeBits ∩ masks choice).card ≤
        threshold + finiteWeight weights (label choice) := by
  intro choice member
  obtain ⟨within, active⟩ := (mem_positions choiceCount allowedBits choice).mp member
  unfold capacityCheck at checked
  have row := (List.all_eq_true.mp checked) choice (List.mem_range.mpr within)
  have alternatives :
      (masks choice).card ≤ threshold + finiteWeight weights (label choice) ∨
      countIn universeBits (masks choice) ≤ threshold + finiteWeight weights (label choice) := by
    simpa [active] using row
  have bound : countIn universeBits (masks choice) ≤
      threshold + finiteWeight weights (label choice) :=
    alternatives.elim
      (fun profile_bound => (countIn_le_card universeBits (masks choice)).trans profile_bound) id
  rw [card_positions_inter pointCount universeBits (masks choice) (bounded choice within)]
  exact bound

/-- A checked sparse capacity row discharges a concrete certificate leaf. -/
theorem checked_noCover (pointCount choiceCount universeBits allowedBits budget : Nat)
    (masks : Nat → Finset Nat) (label : Nat → Int)
    (threshold : Nat) (weights : List (Int × Nat))
    (pairs : 2 ≤ threshold)
    (bounded : ∀ choice < choiceCount, masks choice ⊆ Finset.range pointCount)
    (checked : capacityCheck choiceCount universeBits allowedBits masks label
      threshold weights = true)
    (short : threshold * budget +
      ∑ color ∈ (weights.map Prod.fst).toFinset, finiteWeight weights color <
        (positions pointCount universeBits).card) :
    ¬ Coverable masks label (positions pointCount universeBits) budget
      (positions choiceCount allowedBits) := by
  apply noCover_of_supported_capacity masks label _ budget _ threshold
    (finiteWeight weights) (weights.map Prod.fst).toFinset pairs
  · exact checked_capacities pointCount choiceCount universeBits allowedBits
      masks label threshold weights bounded checked
  · exact finiteWeight_supported weights
  · exact short

theorem positions_label_difference (width allowedBits labelBits : Nat)
    (label : Nat → Int) (color : Int)
    (labels : positions width labelBits =
      (Finset.range width).filter (fun choice => label choice = color)) :
    positions width (Nat.ldiff allowedBits labelBits) =
      (positions width allowedBits).filter (fun choice => label choice ≠ color) := by
  rw [positions_difference, labels]
  ext choice
  simp only [Finset.mem_sdiff, Finset.mem_filter, mem_positions, Finset.mem_range]
  constructor
  · rintro ⟨⟨within, bit⟩, excluded⟩
    exact ⟨⟨within, bit⟩, fun equal => excluded ⟨within, equal⟩⟩
  · rintro ⟨⟨within, bit⟩, different⟩
    exact ⟨⟨within, bit⟩, fun selected => different selected.2⟩

theorem positions_single_difference (width allowedBits singleBits choice : Nat)
    (single : positions width singleBits = {choice}) :
    positions width (Nat.ldiff allowedBits singleBits) =
      (positions width allowedBits).erase choice := by
  rw [positions_difference, single]
  ext other
  simp [and_comm]

/-- Certified bitset transitions instantiate the abstract binary branch rule. -/
theorem checked_branch
    (pointCount choiceCount universeBits allowedBits budget choice : Nat)
    (masks : Nat → Finset Nat) (label : Nat → Int)
    (maskBits labelBits singleBits : Nat)
    (mask : positions pointCount maskBits = masks choice)
    (labels : positions choiceCount labelBits =
      (Finset.range choiceCount).filter (fun other => label other = label choice))
    (single : positions choiceCount singleBits = {choice})
    (included : ¬ Coverable masks label
      (positions pointCount (Nat.ldiff universeBits maskBits)) (budget - 1)
      (positions choiceCount (Nat.ldiff allowedBits labelBits)))
    (excluded : ¬ Coverable masks label (positions pointCount universeBits) budget
      (positions choiceCount (Nat.ldiff allowedBits singleBits))) :
    ¬ Coverable masks label (positions pointCount universeBits) budget
      (positions choiceCount allowedBits) := by
  have remaining_positions :
      positions pointCount (Nat.ldiff universeBits maskBits) =
        positions pointCount universeBits \ masks choice := by
    rw [positions_difference, mask]
  have remaining_labels := positions_label_difference choiceCount allowedBits labelBits
    label (label choice) labels
  have remaining_choices := positions_single_difference choiceCount allowedBits
    singleBits choice single
  apply noCover_of_branch masks label _ budget _ choice
  · simpa only [remaining_positions, remaining_labels] using included
  · simpa only [remaining_choices] using excluded

#print axioms mem_positions
#print axioms positions_difference
#print axioms countIn_le_card
#print axioms card_positions_inter
#print axioms finiteWeight_supported
#print axioms checked_capacities
#print axioms checked_noCover
#print axioms positions_label_difference
#print axioms positions_single_difference
#print axioms checked_branch

end A154258.FiniteCoverBitsets
