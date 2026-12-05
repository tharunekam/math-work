import LookaheadPart00
import LookaheadPart01
import LookaheadPart02
import LookaheadPart03
import LookaheadPart04
import LookaheadPart05
import LookaheadPart06
import LookaheadPart07
import LookaheadPart08
import LookaheadPart09
import LookaheadPart10
import HistoricalCover

namespace Green17Bridge.Historical.Lookahead
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def certifiedGuards : List (List (Literal Nat)) :=
  Part00.guards ++ (Part01.guards ++ (Part02.guards ++ (Part03.guards ++ (Part04.guards ++ (Part05.guards ++ (Part06.guards ++ (Part07.guards ++ (Part08.guards ++ (Part09.guards ++ (Part10.guards))))))))))

theorem certified_count : certifiedGuards.length = 44 := by decide +kernel

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) :
    ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h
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

end Green17Bridge.Historical.Lookahead

#print axioms Green17Bridge.Historical.Lookahead.certified_count
#print axioms Green17Bridge.Historical.Lookahead.certified_excludes
#print axioms Green17Bridge.Historical.Lookahead.unsat_of_remaining
