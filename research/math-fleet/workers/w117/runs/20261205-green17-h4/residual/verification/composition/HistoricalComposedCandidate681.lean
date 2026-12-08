import HistoricalComposedAccepted591
import W02GeometricAssembly02_03
import W02GeometricAssembly04_05
import W02GeometricAssembly06_07
import W02GeometricAssembly08_09
import W02GeometricAssembly10_11
import W02GeometricAssembly12_13
import W02GeometricAssembly14_15
import W02GeometricAssembly16_17
import W02GeometricAssembly18_19

namespace Green17Bridge.Historical.ComposedCandidate681
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- Candidate union of the 591 component inventory and 90 further inherited geometric refutations. All imported prerequisites require ordinary Lean checks. -/
def candidateGuards : List (List (Literal Nat)) :=
  ComposedAccepted591.certifiedGuards ++ (W02GeometricAssembly02_03.guards ++ (W02GeometricAssembly04_05.guards ++ (W02GeometricAssembly06_07.guards ++ (W02GeometricAssembly08_09.guards ++ (W02GeometricAssembly10_11.guards ++ (W02GeometricAssembly12_13.guards ++ (W02GeometricAssembly14_15.guards ++ (W02GeometricAssembly16_17.guards ++ (W02GeometricAssembly18_19.guards)))))))))

theorem candidate_excludes (cube : List (Literal Nat)) (h : cube ∈ candidateGuards) :
    ExcludesCube counterexampleCNF cube := by
  unfold candidateGuards at h
  rcases List.mem_append.mp h with h | h
  · exact ComposedAccepted591.certified_excludes cube h
  · rcases List.mem_append.mp h with h | h
    · exact W02GeometricAssembly02_03.excludes cube h
    · rcases List.mem_append.mp h with h | h
      · exact W02GeometricAssembly04_05.excludes cube h
      · rcases List.mem_append.mp h with h | h
        · exact W02GeometricAssembly06_07.excludes cube h
        · rcases List.mem_append.mp h with h | h
          · exact W02GeometricAssembly08_09.excludes cube h
          · rcases List.mem_append.mp h with h | h
            · exact W02GeometricAssembly10_11.excludes cube h
            · rcases List.mem_append.mp h with h | h
              · exact W02GeometricAssembly12_13.excludes cube h
              · rcases List.mem_append.mp h with h | h
                · exact W02GeometricAssembly14_15.excludes cube h
                · rcases List.mem_append.mp h with h | h
                  · exact W02GeometricAssembly16_17.excludes cube h
                  · exact W02GeometricAssembly18_19.excludes cube h

def remainingGuards : List (List (Literal Nat)) :=
  (historicalTree.guards []).filter (fun cube => decide (cube ∉ candidateGuards))

theorem unsat_of_explicit_remaining
    (remaining : ∀ cube ∈ remainingGuards, ExcludesCube counterexampleCNF cube) :
    counterexampleCNF.Unsat := by
  intro f
  apply Bool.eq_false_iff.mpr
  intro hs
  obtain ⟨cube, htree, hm⟩ := historical_covers f
  by_cases h : cube ∈ candidateGuards
  · exact candidate_excludes cube h f hs hm
  · have hr : cube ∈ remainingGuards := by
      simp [remainingGuards, htree, h]
    exact remaining cube hr f hs hm

end Green17Bridge.Historical.ComposedCandidate681
#print axioms Green17Bridge.Historical.ComposedCandidate681.candidate_excludes
#print axioms Green17Bridge.Historical.ComposedCandidate681.unsat_of_explicit_remaining
