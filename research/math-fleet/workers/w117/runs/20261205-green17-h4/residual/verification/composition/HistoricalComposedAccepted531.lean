import HistoricalComposedV2
import InitialCase27
import V9Terminal1846

namespace Green17Bridge.Historical.ComposedAccepted531
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Add the two separately accepted ordinary-kernel modules to the V2 union. -/
def certifiedGuards : List (List (Literal Nat)) :=
  ComposedV2.certifiedGuards ++ (InitialCase27.guards ++ V9Terminal1846.guards)

theorem certified_excludes (cube : List (Literal Nat))
    (h : cube ∈ certifiedGuards) : ExcludesCube counterexampleCNF cube := by
  simp only [certifiedGuards, List.mem_append] at h
  rcases h with h | h | h
  · exact ComposedV2.certified_excludes cube h
  · exact InitialCase27.excludes cube h
  · exact V9Terminal1846.excludes cube h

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

end Green17Bridge.Historical.ComposedAccepted531
#print axioms Green17Bridge.Historical.ComposedAccepted531.certified_excludes
#print axioms Green17Bridge.Historical.ComposedAccepted531.unsat_of_explicit_remaining
