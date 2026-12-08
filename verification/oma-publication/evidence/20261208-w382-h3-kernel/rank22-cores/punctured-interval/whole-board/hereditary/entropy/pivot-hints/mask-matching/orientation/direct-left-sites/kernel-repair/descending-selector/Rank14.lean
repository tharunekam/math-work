module
prelude
public import DescendingCore
public section
namespace OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalRank14
open _root_.OMA.Erdos142P23Suffix.FourTermInterval
open _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalDecision
open _root_.OMA.Erdos142P23Suffix.Erdos142Interval90.LeftTwentyThree

set_option maxRecDepth 131072 in
def words : List Nat :=
  [25179493254971,29501488639207,29501488639213,29501488639339,29501488639431,29501488639435,29501488639437,29501488639438,30284808480569,30284808484073,30284808484409,30284808484465,30284808484577,31719856024027,31719856024807,31719856024813,31719856024891,31719856024939,31719856025031,31719856025035] ++
  [31719856025037,31719856025038,31719856049863,31719856056007,31719856057543,31719856057797,31719856087515,31719856089499,31719856089561,31719856122321,32588899156919]

def recognized (word : Nat) : Bool := words.contains word

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem enumeration : checkRank recognized 14 = true := by decide +kernel

theorem all_words {s : Nat → Bool} (free : Free s 90) (left : count s 0 45 = 23)
    (suffix : count s 22 23 = 14) : ∃ word, word ∈ words ∧ Known s word := by
  refine rank_covers free left 14 suffix recognized ?_ enumeration
  intro word held hit
  exact ⟨word, List.contains_iff_mem.mp hit, held⟩

#print axioms enumeration
#print axioms all_words
end OMA.Erdos142P23Suffix.Erdos142Interval90.PhysicalRank14
