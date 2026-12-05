import HistoricalRemaining
import LookaheadAssembly
import MultiChoiceAssembly
import HistoricalMulti00
import HistoricalMulti01
import HistoricalMulti02

namespace Green17Bridge.Historical.Composed
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Union of the direct 432, lookahead 44, multichoice 20 and three accepted multipath groups. -/
def certifiedGuards : List (List (Literal Nat)) := Green17Bridge.Historical.certifiedGuards ++ (Lookahead.certifiedGuards ++ (MultiChoice.certifiedGuards ++ (Multi00.guards ++ (Multi01.guards ++ (Multi02.guards)))))

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h | h | h
  · exact Green17Bridge.Historical.certified_excludes cube h
  · exact Lookahead.certified_excludes cube h
  · exact MultiChoice.certified_excludes cube h
  · exact Multi00.excludes cube h
  · exact Multi01.excludes cube h
  · exact Multi02.excludes cube h

/-- Remaining hypotheses concern only the complement of the union. -/
theorem unsat_of_remaining (remaining : ∀ cube ∈ historicalTree.guards [], cube ∉ certifiedGuards → ExcludesCube counterexampleCNF cube) : counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ certifiedGuards
  · exact certified_excludes cube h f hs hm
  · exact remaining cube htree h f hs hm

end Green17Bridge.Historical.Composed
#print axioms Green17Bridge.Historical.Composed.certified_excludes
#print axioms Green17Bridge.Historical.Composed.unsat_of_remaining
