import SharpFibre
import PackedFree
import FibreR32588899680539Physical
import FibreE32588899680539Physical

namespace Erdos142Interval90.SharpFibre.C32588899680539
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SharpFibre Erdos142Interval90.CentralFibre
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def words : List Nat := [5806883396699]

theorem upper {s : Nat → Bool} (free : Free s 90)
    (right : RightContains s 32588899680539) : count s 0 45 ≤ 19 := by
  have impossible := below_of_empty (core := 32588899680539) (k := 20)
    Erdos142Interval90.FibreR32588899680539.alternatives free right
  omega

theorem maximizing_masks {s : Nat → Bool} (free : Free s 90)
    (right : RightContains s 32588899680539) (population : count s 0 45 = 19) :
    mask s 0 45 ∈ words :=
  mask_of_alternatives (words := words) Erdos142Interval90.FibreE32588899680539.alternatives (by decide +kernel)
    free right population

def board (word : Nat) : Nat := word ||| (32588899680539 <<< 45)

private def checkedWitness (word : Nat) : Bool :=
  Erdos142Interval90.PackedFree.check 90 (board word) && decide
    (count (board word).testBit 0 45 = 19 ∧ mask (board word).testBit 0 45 = word ∧
     mask (board word).testBit 45 45 = 32588899680539)

private theorem all_witnesses : words.all checkedWitness = true := by decide +kernel

theorem attained {word : Nat} (member : word ∈ words) :
    Free (board word).testBit 90 ∧ count (board word).testBit 0 45 = 19 ∧
    mask (board word).testBit 0 45 = word ∧ mask (board word).testBit 45 45 = 32588899680539 := by
  have live := List.all_eq_true.mp all_witnesses word member
  simp only [checkedWitness, Bool.and_eq_true, decide_eq_true_eq] at live
  exact ⟨Erdos142Interval90.PackedFree.sound _ _ live.1, live.2⟩

theorem exact_fibre {s : Nat → Bool} (free : Free s 90) (fixed : mask s 45 45 = 32588899680539) :
    count s 0 90 ≤ 40 ∧ (count s 0 90 = 40 ↔ mask s 0 45 = 5806883396699) := by
  have right := right_of_mask fixed
  have card := count_of_mask fixed
  have right_size : count s 45 45 = 21 := card.trans (by decide +kernel)
  have split : count s 0 90 = count s 0 45 + count s 45 45 := count_append s 0 45 45
  have left := upper free right
  refine ⟨by omega, ?_⟩
  constructor
  · intro total
    have member := maximizing_masks free right (by omega)
    simpa [words] using member
  · intro left_mask
    have left_size : count s 0 45 = 19 := (count_of_mask left_mask).trans (by decide +kernel)
    omega

#print axioms exact_fibre
#print axioms upper
#print axioms maximizing_masks
#print axioms attained
end Erdos142Interval90.SharpFibre.C32588899680539
