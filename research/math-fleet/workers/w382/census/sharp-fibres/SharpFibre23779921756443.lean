import SharpFibre
import PackedFree
import FibreR23779921756443Physical
import FibreE23779921756443Physical

namespace Erdos142Interval90.SharpFibre.C23779921756443
open FourTermInterval FourTermInterval.Extrema
open Erdos142Interval90.SharpFibre Erdos142Interval90.CentralFibre
set_option maxRecDepth 65536
set_option maxHeartbeats 0

def words : List Nat := [2027297610843, 2027299183707, 2027312254579, 2035889118300, 4780436649019, 5806883396699]

theorem upper {s : Nat → Bool} (free : Free s 90)
    (right : RightContains s 23779921756443) : count s 0 45 ≤ 19 := by
  have impossible := below_of_empty (core := 23779921756443) (k := 20)
    Erdos142Interval90.FibreR23779921756443.alternatives free right
  omega

theorem maximizing_masks {s : Nat → Bool} (free : Free s 90)
    (right : RightContains s 23779921756443) (population : count s 0 45 = 19) :
    mask s 0 45 ∈ words :=
  mask_of_alternatives (words := words) Erdos142Interval90.FibreE23779921756443.alternatives (by decide +kernel)
    free right population

def board (word : Nat) : Nat := word ||| (23779921756443 <<< 45)

private def checkedWitness (word : Nat) : Bool :=
  Erdos142Interval90.PackedFree.check 90 (board word) && decide
    (count (board word).testBit 0 45 = 19 ∧ mask (board word).testBit 0 45 = word ∧
     mask (board word).testBit 45 45 = 23779921756443)

private theorem all_witnesses : words.all checkedWitness = true := by decide +kernel

theorem attained {word : Nat} (member : word ∈ words) :
    Free (board word).testBit 90 ∧ count (board word).testBit 0 45 = 19 ∧
    mask (board word).testBit 0 45 = word ∧ mask (board word).testBit 45 45 = 23779921756443 := by
  have live := List.all_eq_true.mp all_witnesses word member
  simp only [checkedWitness, Bool.and_eq_true, decide_eq_true_eq] at live
  exact ⟨Erdos142Interval90.PackedFree.sound _ _ live.1, live.2⟩

#print axioms upper
#print axioms maximizing_masks
#print axioms attained
end Erdos142Interval90.SharpFibre.C23779921756443
