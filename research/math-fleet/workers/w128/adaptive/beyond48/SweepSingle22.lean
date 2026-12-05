import SingleCover
namespace FourTermInterval.DensitySweep.Single22

def prior : List Nat := [0, 2, 3, 4, 7, 8, 9, 18, 19, 21, 23, 24, 26, 28, 34, 35, 36, 39, 40, 41, 43, 44]
private def available : List Nat := [61, 66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]
private def cells : List Chunk := [⟨45,2,10⟩, ⟨65,2,13⟩, ⟨46,2,10⟩, ⟨66,2,12⟩]
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem admissible : (List.range' 45 45).filter (allowed prior) = available := by decide +kernel
private theorem coverValid : validCover cells = true := by decide +kernel
private theorem price : coverBound available cells ≤ 17 := by decide +kernel

theorem upper (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (hp : ∀ i ∈ prior, s i = true) : count s 45 45 ≤ 17 :=
  bySingleCover table free prior hp available admissible cells coverValid 17 price

#print axioms upper
end FourTermInterval.DensitySweep.Single22
