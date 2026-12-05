import HistoricalPart00
import HistoricalPart01
import HistoricalPart02
import HistoricalPart03
import HistoricalPart04
import HistoricalPart05
import HistoricalPart06
import HistoricalPart07
import HistoricalPart08
import HistoricalPart09
import HistoricalPart10
import HistoricalPart11
import HistoricalPart12
import HistoricalPart13
import HistoricalPart14
import HistoricalPart15
import HistoricalPart16
import HistoricalPart17
import HistoricalCover

namespace Green17Bridge.Historical

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def certifiedGuards : List (List (Literal Nat)) :=
  Part00.guards ++ (Part01.guards ++ (Part02.guards ++ (Part03.guards ++ (Part04.guards ++ (Part05.guards ++ (Part06.guards ++ (Part07.guards ++ (Part08.guards ++ (Part09.guards ++ (Part10.guards ++ (Part11.guards ++ (Part12.guards ++ (Part13.guards ++ (Part14.guards ++ (Part15.guards ++ (Part16.guards ++ (Part17.guards)))))))))))))))))

theorem certified_count : certifiedGuards.length = 432 := by decide +kernel

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) :
    ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact Part00.excludes cube h
  · exact Part01.excludes cube h
  · exact Part02.excludes cube h
  · exact Part03.excludes cube h
  · exact Part04.excludes cube h
  · exact Part05.excludes cube h
  · exact Part06.excludes cube h
  · exact Part07.excludes cube h
  · exact Part08.excludes cube h
  · exact Part09.excludes cube h
  · exact Part10.excludes cube h
  · exact Part11.excludes cube h
  · exact Part12.excludes cube h
  · exact Part13.excludes cube h
  · exact Part14.excludes cube h
  · exact Part15.excludes cube h
  · exact Part16.excludes cube h
  · exact Part17.excludes cube h

/-- It suffices to exclude the other original terminal guards in the exhaustive historical tree. -/
theorem unsat_of_remaining
    (remaining : ∀ cube ∈ historicalTree.guards [], cube ∉ certifiedGuards →
      ExcludesCube counterexampleCNF cube) : counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ certifiedGuards
  · exact certified_excludes cube h f hs hm
  · exact remaining cube htree h f hs hm

end Green17Bridge.Historical

#print axioms Green17Bridge.Historical.certified_count
#print axioms Green17Bridge.Historical.certified_excludes
#print axioms Green17Bridge.Historical.unsat_of_remaining
