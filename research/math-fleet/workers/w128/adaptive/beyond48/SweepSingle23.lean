import SingleCover
namespace FourTermInterval.DensitySweep.Single23

def prior : List Nat := [0, 1, 2, 4, 5, 9, 10, 11, 19, 20, 21, 23, 24, 26, 27, 33, 34, 36, 37, 38, 42, 43, 44]
private def available : List Nat := [66, 67, 68, 69, 70, 71, 72, 73, 74, 75, 76, 77, 78, 79, 80, 81, 82, 83, 84, 85, 86, 87, 88, 89]
private def cells : List Chunk := [⟨45,2,10⟩, ⟨65,2,13⟩, ⟨46,2,10⟩, ⟨66,2,12⟩]
set_option maxRecDepth 32768
set_option maxHeartbeats 0
private theorem admissible : (List.range' 45 45).filter (allowed prior) = available := by decide +kernel
private theorem coverValid : validCover cells = true := by decide +kernel
private theorem price : coverBound available cells ≤ 16 := by decide +kernel

theorem upper (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (hp : ∀ i ∈ prior, s i = true) : count s 45 45 ≤ 16 :=
  bySingleCover table free prior hp available admissible cells coverValid 16 price

#print axioms upper
end FourTermInterval.DensitySweep.Single23
