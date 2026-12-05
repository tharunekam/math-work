import TwoLevelPart00
import TwoLevelPart01
import TwoLevelPart02
import TwoLevelPart03
import TwoLevelPart04
import TwoLevelPart05
import HistoricalCover

namespace Green17Bridge.Historical.TwoLevel
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def certifiedGuards : List (List (Literal Nat)) := Part00.guards ++ (Part01.guards ++ (Part02.guards ++ (Part03.guards ++ (Part04.guards ++ (Part05.guards)))))
theorem certified_count : certifiedGuards.length = 22 := by decide +kernel

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact Part00.excludes cube h
  · exact Part01.excludes cube h
  · exact Part02.excludes cube h
  · exact Part03.excludes cube h
  · exact Part04.excludes cube h
  · exact Part05.excludes cube h

theorem unsat_of_remaining (remaining : ∀ cube ∈ historicalTree.guards [], cube ∉ certifiedGuards → ExcludesCube counterexampleCNF cube) : counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ certifiedGuards
  · exact certified_excludes cube h f hs hm
  · exact remaining cube htree h f hs hm

end Green17Bridge.Historical.TwoLevel
#print axioms Green17Bridge.Historical.TwoLevel.certified_count
#print axioms Green17Bridge.Historical.TwoLevel.certified_excludes
#print axioms Green17Bridge.Historical.TwoLevel.unsat_of_remaining
