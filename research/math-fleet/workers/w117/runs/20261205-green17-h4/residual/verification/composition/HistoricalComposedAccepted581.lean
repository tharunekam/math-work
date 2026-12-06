import HistoricalComposedAccepted531
import InitialCase25
import InitialCase26
import V16UnitAssembly

namespace Green17Bridge.Historical.ComposedAccepted581
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Candidate extension of the pending 531 composition, using two accepted initial modules and the 48 original-only V16 unit/multipath refutations. -/
def certifiedGuards : List (List (Literal Nat)) :=
  ComposedAccepted531.certifiedGuards ++ (InitialCase25.guards ++ (InitialCase26.guards ++ V16UnitAssembly.guards))

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h | h
  · exact ComposedAccepted531.certified_excludes cube h
  · exact InitialCase25.excludes cube h
  · exact InitialCase26.excludes cube h
  · exact V16UnitAssembly.excludes cube h

def remainingGuards : List (List (Literal Nat)) :=
  (historicalTree.guards []).filter (fun cube => decide (cube ∉ certifiedGuards))

theorem unsat_of_explicit_remaining
    (remaining : ∀ cube ∈ remainingGuards, ExcludesCube counterexampleCNF cube) :
    counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ certifiedGuards
  · exact certified_excludes cube h f hs hm
  · have hr : cube ∈ remainingGuards := by
      simp [remainingGuards, htree, h]
    exact remaining cube hr f hs hm

end Green17Bridge.Historical.ComposedAccepted581
#print axioms Green17Bridge.Historical.ComposedAccepted581.certified_excludes
#print axioms Green17Bridge.Historical.ComposedAccepted581.unsat_of_explicit_remaining
