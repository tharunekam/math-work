import SweepCovers

namespace FourTermInterval.DensitySweep.Branch21

def prior : List Nat := [0, 1, 3, 4, 8, 10, 11, 17, 21, 22, 23, 25, 26, 28, 34, 36, 38, 39, 41, 42, 44]

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem rejected : search (partitionBound covers) 45 true
    ((List.range' 45 45).filter (allowed prior)) prior 20 = false := by decide +kernel

theorem upper (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (hp : ∀ i ∈ prior, s i = true) : count s 45 45 ≤ 19 :=
  checkedSuffix table free prior hp 19 rejected

#print axioms upper
end FourTermInterval.DensitySweep.Branch21
