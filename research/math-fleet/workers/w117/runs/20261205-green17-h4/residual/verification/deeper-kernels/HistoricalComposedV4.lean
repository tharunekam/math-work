import HistoricalComposedV3
import DeeperFive
import ResidualSlice00
import ResidualSlice01
import ResidualSlice02
import ResidualSlice03
import ResidualSlice04

namespace Green17Bridge.Historical.ComposedV4
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def newlyCertifiedGuards : List (List (Literal Nat)) := DeeperFive.guards ++ (ResidualSlice00.guards ++ (ResidualSlice01.guards ++ (ResidualSlice02.guards ++ (ResidualSlice03.guards ++ (ResidualSlice04.guards)))))

theorem newly_certified_count : newlyCertifiedGuards.length = 22 := by decide +kernel

theorem excludes (cube : List (Literal Nat)) (h : cube ∈ newlyCertifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [newlyCertifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact DeeperFive.excludes cube h
  · exact ResidualSlice00.excludes cube h
  · exact ResidualSlice01.excludes cube h
  · exact ResidualSlice02.excludes cube h
  · exact ResidualSlice03.excludes cube h
  · exact ResidualSlice04.excludes cube h

def remainingGuards : List (List (Literal Nat)) :=
  ComposedV3.remainingGuards.filter (fun cube => decide (cube ∉ newlyCertifiedGuards))

theorem unsat_of_explicit_remaining
    (remaining : ∀ cube ∈ remainingGuards, ExcludesCube counterexampleCNF cube) :
    counterexampleCNF.Unsat := by
  apply ComposedV3.unsat_of_explicit_remaining
  intro cube h
  by_cases hm : cube ∈ newlyCertifiedGuards
  · exact excludes cube hm
  · exact remaining cube (by simp [remainingGuards, h, hm])

end Green17Bridge.Historical.ComposedV4
#print axioms Green17Bridge.Historical.ComposedV4.newly_certified_count
#print axioms Green17Bridge.Historical.ComposedV4.excludes
#print axioms Green17Bridge.Historical.ComposedV4.unsat_of_explicit_remaining
