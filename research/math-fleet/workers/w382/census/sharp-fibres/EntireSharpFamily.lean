import SharpFibre23779921756443
import PhysicalChoices
import FibreD32584605761851Physical
import FibreD32588899680571Physical

namespace Erdos142Interval90.SharpFibre.EntireFamily
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.CatalogueCNF Erdos142Interval90.CentralFibre
open Erdos142Interval90.PhysicalChoices Erdos142Interval90.SharpFibre

abbrev core : Nat := 23779921756443
abbrev broad := C23779921756443.words

def permitted : Nat → Nat
  | 2027297610843 => 23792807706907
  | 2027299183707 => 23792807706907
  | 2027312254579 => 23792807706907
  | 2035889118300 => 23792806658331
  | 4780436649019 => 23861526135067
  | 5806883396699 => 32657620205851
  | _ => 0

def winners : List (Nat × Nat) :=
  [(5806883396699, 32588899680539), (13228586884187, 32588899680571)]

private def rightHeader (word : Nat) : Bool :=
  decide (count word.testBit 0 45 ≤ 22 ∧
    (count word.testBit 0 45 = 22 → word = 32584605761851 ∨ word = 32588899680571))

private def leftHeader (left : Nat) : Bool :=
  allowedCheck left core (permitted left) &&
    (choices left core (permitted left)).all (fun right => decide
      (count right.testBit 0 45 ≤ 21 ∧
       (count right.testBit 0 45 = 21 → (left, right) ∈ winners)))

set_option maxHeartbeats 0
set_option maxRecDepth 65536

private theorem base_allowed : allowedCheck 0 core 32657620468155 = true := by decide +kernel

private theorem right_headers :
    (choices 0 core 32657620468155).all rightHeader = true := by decide +kernel

private theorem left_headers : broad.all leftHeader = true := by decide +kernel

private theorem right_range {s : Nat → Bool} (free : Free s 90) (known : RightContains s core) :
    count s 45 45 ≤ 22 ∧ (count s 45 45 = 22 →
      mask s 45 45 = 32584605761851 ∨ mask s 45 45 = 32588899680571) := by
  have empty : Contains s 45 0 := by
    intro j _ bit
    simp at bit
  have included := choices_cover free (by decide : 0 < 2^45) empty known base_allowed
  have data := List.all_eq_true.mp right_headers _ included
  have values := of_decide_eq_true data
  have count_eq : count s 45 45 = count (mask s 45 45).testBit 0 45 := count_of_mask rfl
  simpa only [← count_eq] using values

private theorem listed_right {s : Nat → Bool} (free : Free s 90) (known : RightContains s core)
    (nineteen : count s 0 45 = 19) :
    count s 45 45 ≤ 21 ∧
      (count s 45 45 = 21 → (mask s 0 45, mask s 45 45) ∈ winners) := by
  have listed := C23779921756443.maximizing_masks free known nineteen
  have checked := List.all_eq_true.mp left_headers _ listed
  simp only [leftHeader, Bool.and_eq_true] at checked
  have actual : Contains s 45 (mask s 0 45) := by
    intro j inside bit
    simpa only [mask_testBit s 0 45 j inside, Nat.zero_add] using bit
  have small : mask s 0 45 < 2^45 := TruthColumns.mask_bounded s 0 45
  have feasible := choices_cover free small actual known checked.1
  have result := of_decide_eq_true (List.all_eq_true.mp checked.2 _ feasible)
  have count_eq : count s 45 45 = count (mask s 45 45).testBit 0 45 := count_of_mask rfl
  simpa only [← count_eq] using result

private theorem two_dense_cases {s : Nat → Bool} (free : Free s 90)
    (left : count s 0 45 = 18)
    (possibilities : mask s 45 45 = 32584605761851 ∨ mask s 45 45 = 32588899680571) :
    (mask s 0 45, mask s 45 45) ∈ winners := by
  rcases possibilities with first | second
  · have low := below_of_empty (k := 18) FibreD32584605761851.alternatives free (right_of_mask first)
    omega
  · have exact_mask := mask_of_alternatives (words := [13228586884187])
      FibreD32588899680571.alternatives (by decide +kernel) free (right_of_mask second) left
    have single : mask s 0 45 = 13228586884187 := by simpa using exact_mask
    simp [winners, single, second]

/-- The whole interval bound and all equality cases under the eighteen-site hypothesis. -/
theorem whole_interval {s : Nat → Bool} (free : Free s 90) (known : RightContains s core) :
    count s 0 90 ≤ 40 ∧
      (count s 0 90 = 40 ↔ (mask s 0 45, mask s 45 45) ∈ winners) := by
  have l := C23779921756443.upper free known
  have r := right_range free known
  have right_bound := r.1
  have sum : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  constructor
  · by_cases top : count s 0 45 = 19
    · have limit := (listed_right free known top).1
      omega
    · omega
  · constructor
    · intro total
      by_cases top : count s 0 45 = 19
      · exact (listed_right free known top).2 (by omega)
      · exact two_dense_cases free (by omega) (r.2 (by omega))
    · intro member
      simp only [winners, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨l₁, r₁⟩ | ⟨l₂, r₂⟩
      · have left_size : count s 0 45 = 19 := (count_of_mask l₁).trans (by decide +kernel)
        have right_size : count s 45 45 = 21 := (count_of_mask r₁).trans (by decide +kernel)
        omega
      · have left_size : count s 0 45 = 18 := (count_of_mask l₂).trans (by decide +kernel)
        have right_size : count s 45 45 = 22 := (count_of_mask r₂).trans (by decide +kernel)
        omega

private def witnessCheck (p : Nat × Nat) : Bool :=
  let word := pair p.1 p.2
  PackedFree.check 90 word && decide (
    count word.testBit 0 90 = 40 ∧ mask word.testBit 0 45 = p.1 ∧
    mask word.testBit 45 45 = p.2 ∧ (p.2 &&& core) = core)

private theorem witness_rows : winners.all witnessCheck = true := by decide +kernel

theorem attained {left right : Nat} (member : (left, right) ∈ winners) :
    Free (pair left right).testBit 90 ∧ count (pair left right).testBit 0 90 = 40 ∧
    mask (pair left right).testBit 0 45 = left ∧ mask (pair left right).testBit 45 45 = right ∧
    right &&& core = core := by
  have verified := List.all_eq_true.mp witness_rows (left, right) member
  simp only [witnessCheck, Bool.and_eq_true, decide_eq_true_eq] at verified
  exact ⟨PackedFree.sound _ _ verified.1, verified.2⟩

#print axioms whole_interval
#print axioms attained
end Erdos142Interval90.SharpFibre.EntireFamily
