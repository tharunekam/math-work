import HistoricalRemaining
import LookaheadAssembly
import MultiChoiceAssembly
import HistoricalMulti00
import HistoricalMulti01
import HistoricalMulti02
import TwoLevelAssembly

namespace Green17Bridge.Historical.ComposedV2
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Union of the direct 432, lookahead 44, multichoice 20 three accepted multipath groups, and the 22 two-level certificates. -/
def certifiedGuards : List (List (Literal Nat)) := Green17Bridge.Historical.certifiedGuards ++ (Lookahead.certifiedGuards ++ (MultiChoice.certifiedGuards ++ (Multi00.guards ++ (Multi01.guards ++ ((Multi02.guards ++ TwoLevel.certifiedGuards))))))

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h | h | h | h
  · exact Green17Bridge.Historical.certified_excludes cube h
  · exact Lookahead.certified_excludes cube h
  · exact MultiChoice.certified_excludes cube h
  · exact Multi00.excludes cube h
  · exact Multi01.excludes cube h
  · exact Multi02.excludes cube h
  · exact TwoLevel.certified_excludes cube h

/-- Remaining hypotheses concern only the complement of the union. -/
theorem unsat_of_remaining (remaining : ∀ cube ∈ historicalTree.guards [], cube ∉ certifiedGuards → ExcludesCube counterexampleCNF cube) : counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ certifiedGuards
  · exact certified_excludes cube h f hs hm
  · exact remaining cube htree h f hs hm

/-- Explicit finite residual, rather than a hypothesis about all original leaves. -/
def remainingGuards : List (List (Literal Nat)) :=
  (historicalTree.guards []).filter (fun cube => decide (cube ∉ certifiedGuards))

theorem unsat_of_explicit_remaining
    (remaining : ∀ cube ∈ remainingGuards, ExcludesCube counterexampleCNF cube) :
    counterexampleCNF.Unsat := by
  apply unsat_of_remaining
  intro cube htree h
  apply remaining cube
  simp [remainingGuards, htree, h]

end Green17Bridge.Historical.ComposedV2
#print axioms Green17Bridge.Historical.ComposedV2.certified_excludes
#print axioms Green17Bridge.Historical.ComposedV2.unsat_of_remaining

#print axioms Green17Bridge.Historical.ComposedV2.unsat_of_explicit_remaining
