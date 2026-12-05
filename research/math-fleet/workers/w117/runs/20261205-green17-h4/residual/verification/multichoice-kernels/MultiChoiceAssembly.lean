import MultiChoicePart00
import MultiChoicePart01
import MultiChoicePart02
import MultiChoicePart03
import MultiChoicePart04
import HistoricalCover

namespace Green17Bridge.Historical.MultiChoice
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def certifiedGuards : List (List (Literal Nat)) := Part00.guards ++ (Part01.guards ++ (Part02.guards ++ (Part03.guards ++ (Part04.guards))))

theorem certified_count : certifiedGuards.length = 20 := by decide +kernel

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h | h
  · exact Part00.excludes cube h
  · exact Part01.excludes cube h
  · exact Part02.excludes cube h
  · exact Part03.excludes cube h
  · exact Part04.excludes cube h

theorem unsat_of_remaining (remaining : ∀ cube ∈ historicalTree.guards [], cube ∉ certifiedGuards → ExcludesCube counterexampleCNF cube) : counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ certifiedGuards
  · exact certified_excludes cube h f hs hm
  · exact remaining cube htree h f hs hm

end Green17Bridge.Historical.MultiChoice

#print axioms Green17Bridge.Historical.MultiChoice.certified_count
#print axioms Green17Bridge.Historical.MultiChoice.certified_excludes
#print axioms Green17Bridge.Historical.MultiChoice.unsat_of_remaining
