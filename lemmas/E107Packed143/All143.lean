import CertifiedWords
import DecisionCase005
import DecisionCase011
import DecisionCase014
import DecisionCase019
import DecisionCase028
import DecisionCase075
import DecisionCase184
import DecisionCase185
import DecisionCase191
import DecisionCase336
import DecisionCase337
import DecisionCase453
import DecisionCase510
import DecisionCase513
import DecisionCase534
import DecisionCase563
import DecisionCase564
import DecisionCase576
import DecisionCase754
import DecisionCase762
import DecisionCase770
import DecisionCase843
import DecisionBatch000
import DecisionBatch004
import DecisionBatch008
import DecisionBatch012
import DecisionBatch016

namespace E107.PackedDecision
open E107.PackedUnitCases Fleet107
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem excludes_all_143 (word : Nat) (h : word ∈ certifiedWords) (v : Nat → Bool)
    (base : ∀ j, j < 9538 → (baseAt j).Holds v)
    (bits : ∀ j, j < 14 → v (unitIndex j) = word.testBit j) : False := by
  rcases List.mem_append.mp h with direct | split
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp direct
    exact no_interpretation hc v base bits
  · simp only [splitWords, List.mem_cons, List.not_mem_nil, or_false] at split
    rcases split with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact excludes_case_005 v base bits
    · exact excludes_case_009 v base bits
    · exact excludes_case_011 v base bits
    · exact excludes_case_014 v base bits
    · exact excludes_case_019 v base bits
    · exact excludes_case_020 v base bits
    · exact excludes_case_023 v base bits
    · exact excludes_case_024 v base bits
    · exact excludes_case_028 v base bits
    · exact excludes_case_029 v base bits
    · exact excludes_case_054 v base bits
    · exact excludes_case_061 v base bits
    · exact excludes_case_075 v base bits
    · exact excludes_case_080 v base bits
    · exact excludes_case_084 v base bits
    · exact excludes_case_184 v base bits
    · exact excludes_case_185 v base bits
    · exact excludes_case_191 v base bits
    · exact excludes_case_192 v base bits
    · exact excludes_case_209 v base bits
    · exact excludes_case_336 v base bits
    · exact excludes_case_337 v base bits
    · exact excludes_case_354 v base bits
    · exact excludes_case_444 v base bits
    · exact excludes_case_453 v base bits
    · exact excludes_case_510 v base bits
    · exact excludes_case_513 v base bits
    · exact excludes_case_530 v base bits
    · exact excludes_case_534 v base bits
    · exact excludes_case_563 v base bits
    · exact excludes_case_564 v base bits
    · exact excludes_case_576 v base bits
    · exact excludes_case_578 v base bits
    · exact excludes_case_594 v base bits
    · exact excludes_case_754 v base bits
    · exact excludes_case_762 v base bits
    · exact excludes_case_770 v base bits
    · exact excludes_case_813 v base bits
    · exact excludes_case_843 v base bits
    · exact excludes_case_904 v base bits
    · exact excludes_case_910 v base bits
    · exact excludes_case_963 v base bits

#print axioms excludes_all_143
end E107.PackedDecision
