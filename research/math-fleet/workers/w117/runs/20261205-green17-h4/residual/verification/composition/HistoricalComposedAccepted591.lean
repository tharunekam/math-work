import HistoricalComposedAccepted581
import W02GeometricAssembly

namespace Green17Bridge.Historical.ComposedAccepted591
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Candidate composition of the 581 source-bound component exclusions and ten disjoint ordinary-Lean-accepted inherited W02 geometric exclusions. -/
def certifiedGuards : List (List (Literal Nat)) :=
  ComposedAccepted581.certifiedGuards ++ W02GeometricAssembly.guards

theorem certified_excludes (cube : List (Literal Nat)) (h : cube ∈ certifiedGuards) :
    ExcludesCube counterexampleCNF cube := by
  rcases List.mem_append.mp h with h | h
  · exact ComposedAccepted581.certified_excludes cube h
  · exact W02GeometricAssembly.excludes cube h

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

end Green17Bridge.Historical.ComposedAccepted591
#print axioms Green17Bridge.Historical.ComposedAccepted591.certified_excludes
#print axioms Green17Bridge.Historical.ComposedAccepted591.unsat_of_explicit_remaining
