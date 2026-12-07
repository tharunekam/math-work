import W844SevenGroups
import W844AllPrefix
import W844SevenLow94
import W844SevenLow590
import W844SevenLow10425
import W844SevenOffsetsLow
import W844SevenOffsetsHigh

namespace W844SevenVerified

theorem counts : W844SevenGroups.Correct Nat.primeCounting W844SevenGroups.exactPairs := by
  obtain ⟨a23,a25,a26,a29⟩ := W844AllPrefix.first_four
  obtain ⟨w17,w19,w22,w23⟩ := W844SevenOffsetsLow.result
  obtain ⟨w25,w26,w29,_⟩ := W844SevenOffsetsHigh.result
  exact W844SevenGroups.checked_counts Nat.primeCounting
    W844SevenLow94.RankWheel94.first_anchor W844SevenLow590.CompactRank590Wheel.exact_count
    W844SevenLow10425.CompactRank10425Wheel.exact_count a23 a25 a26 a29
    w17 w19 w22 w23 w25 w26 w29

theorem exclusions : ∀ e ∈ W844SevenGroups.encoded,
    Nat.primeCounting ((e%32)*(e/32+1322164)-20868473) ≠ e/32 :=
  W844SevenGroups.exclusions Nat.primeCounting counts

end W844SevenVerified

#print axioms W844SevenVerified.counts
#print axioms W844SevenVerified.exclusions
