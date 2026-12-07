import ExactWidth23
import LeftZddTable
import PackedFree
import PartitionChoice

namespace Erdos142Interval90.PartitionExample
open FourTermInterval FourTermInterval.GroupedMask
open Erdos142Interval90.PhysicalMaskedDecision (availableWord)

def seed : Nat := 746279273365
def firstFootprint : Nat := 1347969
def secondFootprint : Nat := 1487105
def known (p : Nat) := seed ||| (p <<< 45)
def pair (p : Nat) : Nat × Nat :=
  let w := availableWord (known p) 0
  (cost MaskCapacity.Width23.cap w 45 [22,23],cost MaskCapacity.Width23.cap w 45 [23,22])

theorem two_lefts : LeftZdd.member 746279273399 = true ∧ LeftZdd.member 746279275421 = true ∧
    746279273399 &&& 746279275421 = seed := by decide +kernel

theorem listed : Positive22.member firstFootprint = true ∧ Positive22.member secondFootprint = true :=
  by decide +kernel

theorem first_prefix : Free (known firstFootprint).testBit 67 :=
  PackedFree.sound _ _ (by decide +kernel)
theorem second_prefix : Free (known secondFootprint).testBit 67 :=
  PackedFree.sound _ _ (by decide +kernel)

theorem right_witnesses :
    ∃ a b : Nat, Free a.testBit 45 ∧ Free b.testBit 45 ∧
      count a.testBit 0 45 = 20 ∧ count b.testBit 0 45 = 20 ∧
      a % 2^22 = firstFootprint ∧ b % 2^22 = secondFootprint := by
  refine ⟨25538124353921,32608383054081,PackedFree.sound _ _ (by decide +kernel),
    PackedFree.sound _ _ (by decide +kernel),?_⟩
  decide +kernel

theorem opposite_partitions : pair firstFootprint = (19,20) ∧ pair secondFootprint = (20,19) :=
  by decide +kernel

#print axioms two_lefts
#print axioms first_prefix
#print axioms right_witnesses
#print axioms opposite_partitions
end Erdos142Interval90.PartitionExample
