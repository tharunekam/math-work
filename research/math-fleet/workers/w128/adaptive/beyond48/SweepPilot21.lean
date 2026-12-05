import SweepCovers

namespace FourTermInterval.DensitySweep.Pilot21

def prior : List Nat := [1, 3, 4, 6, 9, 10, 11, 13, 22, 23, 24, 26, 27, 30, 32, 35, 36, 39, 40, 41, 43]

set_option maxHeartbeats 0
set_option maxRecDepth 32768

theorem rejected : search (partitionBound covers) 45 true
    ((List.range' 45 45).filter (allowed prior)) prior 20 = false := by decide +kernel

theorem upper (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (hp : ∀ i ∈ prior, s i = true) : count s 45 45 ≤ 19 :=
  checkedSuffix table free prior hp 19 rejected

#print axioms upper
end FourTermInterval.DensitySweep.Pilot21
