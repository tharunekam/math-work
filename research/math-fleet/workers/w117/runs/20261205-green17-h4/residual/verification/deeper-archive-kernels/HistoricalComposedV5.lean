import HistoricalComposedV4
import DeeperArchive00
import DeeperArchive01
import DeeperArchive02
import DeeperArchive03

namespace Green17Bridge.Historical.ComposedV5
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def newlyCertifiedGuards : List (List (Literal Nat)) :=
  DeeperArchive00.guards ++ (DeeperArchive01.guards ++ (DeeperArchive02.guards ++ DeeperArchive03.guards))

theorem newly_certified_count : newlyCertifiedGuards.length = 11 := by decide +kernel

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ newlyCertifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [newlyCertifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h
  · exact DeeperArchive00.excludes cube h
  · exact DeeperArchive01.excludes cube h
  · exact DeeperArchive02.excludes cube h
  · exact DeeperArchive03.excludes cube h

def remainingGuards : List (List (Literal Nat)) :=
  ComposedV4.remainingGuards.filter (fun cube => decide (cube ∉ newlyCertifiedGuards))

theorem unsat_of_explicit_remaining
    (remaining : ∀ cube ∈ remainingGuards, ExcludesCube counterexampleCNF cube) :
    counterexampleCNF.Unsat := by
  apply ComposedV4.unsat_of_explicit_remaining
  intro cube h
  by_cases hm : cube ∈ newlyCertifiedGuards
  · exact excludes cube hm
  · exact remaining cube (by simp [remainingGuards, h, hm])

end Green17Bridge.Historical.ComposedV5
#print axioms Green17Bridge.Historical.ComposedV5.newly_certified_count
#print axioms Green17Bridge.Historical.ComposedV5.excludes
#print axioms Green17Bridge.Historical.ComposedV5.unsat_of_explicit_remaining
