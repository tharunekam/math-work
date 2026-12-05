import PartitionBound

namespace FourTermInterval.DensitySweep

def covers : List (List Chunk) := [
  [⟨45,1,15⟩, ⟨60,1,15⟩, ⟨75,1,15⟩],
  [⟨45,1,10⟩, ⟨55,1,15⟩, ⟨70,1,15⟩, ⟨85,1,5⟩],
  [⟨45,1,5⟩, ⟨50,1,15⟩, ⟨65,1,15⟩, ⟨80,1,10⟩],
  [⟨45,3,15⟩, ⟨46,3,15⟩, ⟨47,3,15⟩],
  [⟨45,3,10⟩, ⟨75,3,5⟩, ⟨46,3,10⟩, ⟨76,3,5⟩, ⟨47,3,10⟩, ⟨77,3,5⟩],
  [⟨45,3,5⟩, ⟨60,3,10⟩, ⟨46,3,5⟩, ⟨61,3,10⟩, ⟨47,3,5⟩, ⟨62,3,10⟩],
  [⟨45,2,15⟩, ⟨75,2,8⟩, ⟨46,2,15⟩, ⟨76,2,7⟩],
  [⟨45,2,10⟩, ⟨65,2,13⟩, ⟨46,2,10⟩, ⟨66,2,12⟩],
  [⟨45,2,5⟩, ⟨55,2,15⟩, ⟨85,2,3⟩, ⟨46,2,5⟩, ⟨56,2,15⟩, ⟨86,2,2⟩],
  [⟨45,4,12⟩, ⟨46,4,11⟩, ⟨47,4,11⟩, ⟨48,4,11⟩],
  [⟨45,4,10⟩, ⟨85,4,2⟩, ⟨46,4,10⟩, ⟨86,1,1⟩, ⟨47,4,10⟩, ⟨87,1,1⟩, ⟨48,4,10⟩, ⟨88,1,1⟩],
  [⟨45,4,5⟩, ⟨65,4,7⟩, ⟨46,4,5⟩, ⟨66,4,6⟩, ⟨47,4,5⟩, ⟨67,4,6⟩, ⟨48,4,5⟩, ⟨68,4,6⟩]
]

theorem coversValid : covers.all validCover = true := by decide +kernel

theorem checkedSuffix (table : AffineRankSound) {s : Nat → Bool} (free : Free s 90)
    (prior : List Nat) (hp : ∀ i ∈ prior, s i = true) (bound : Nat)
    (reject : search (partitionBound covers) 45 true
      ((List.range' 45 45).filter (allowed prior)) prior (bound+1) = false) : count s 45 45 ≤ bound :=
  suffix_upper free prior hp (partitionBound covers) bound (partitionBound_sound table free covers coversValid) reject

#print axioms checkedSuffix
end FourTermInterval.DensitySweep
