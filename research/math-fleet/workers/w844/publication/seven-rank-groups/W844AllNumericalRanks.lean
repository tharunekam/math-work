import W844SevenVerified
import W844FifthClosed

/-! Absolute prime counts at every argument of the 82 registered rank exclusions.
The seven earlier groups reuse their checked public donor proofs. The last four
use the original public high-window offsets and W844's exact fifth endpoint. -/

namespace W844AllNumericalRanks

def finalFour : List (Nat × Nat) :=
  [(30110134441897, 1003670521508),
   (30110134442137, 1003670521520),
   (30110134442287, 1003670521524),
   (30110134442767, 1003670521543)]

def allCounts : List (Nat × Nat) := W844SevenGroups.exactPairs ++ finalFour

def encoded : List Nat := W844SevenGroups.encoded ++ [32117456688510, 32117456688766, 32117456688926, 32117456689438]

theorem counts_final : W844SevenGroups.Correct Nat.primeCounting finalFour := by
  obtain ⟨_, _, _, w30⟩ := W844SevenOffsetsHigh.result
  intro t ht
  simp only [finalFour, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact W844Fifth.exact_count
  · change Nat.primeCounting 30110134442137 = 1003670521520
    calc
      Nat.primeCounting 30110134442137 = Nat.primeCounting 30110134441897 + 12 :=
        w30 (30110134442137, 12) (by decide)
      _ = 1003670521520 := by rw [W844Fifth.exact_count]
  · change Nat.primeCounting 30110134442287 = 1003670521524
    calc
      Nat.primeCounting 30110134442287 = Nat.primeCounting 30110134441897 + 16 :=
        w30 (30110134442287, 16) (by decide)
      _ = 1003670521524 := by rw [W844Fifth.exact_count]
  · change Nat.primeCounting 30110134442767 = 1003670521543
    calc
      Nat.primeCounting 30110134442767 = Nat.primeCounting 30110134441897 + 35 :=
        w30 (30110134442767, 35) (by decide)
      _ = 1003670521543 := by rw [W844Fifth.exact_count]

theorem counts : W844SevenGroups.Correct Nat.primeCounting allCounts := by
  intro t ht
  change t ∈ W844SevenGroups.exactPairs ++ finalFour at ht
  rcases List.mem_append.mp ht with before | last
  · exact W844SevenVerified.counts t before
  · exact counts_final t last

theorem count_length : allCounts.length = 82 := by decide

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem arguments_match :
    encoded.map (fun e => (e % 32) * (e / 32 + 1322164) - 20868473) =
      allCounts.map Prod.fst := by decide

end W844AllNumericalRanks

#print axioms W844AllNumericalRanks.counts
#print axioms W844AllNumericalRanks.arguments_match
