import HistoricalComposedV2
import ParentAssembly

namespace Green17Bridge.Historical.ComposedV3
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- A parent cube is matched whenever every one of its signed literals occurs. -/
def coveredByParent (cube : List (Literal Nat)) : Bool :=
  ParentCover.certifiedPrefixes.any (fun prefix => prefix.all (fun l => cube.contains l))

theorem excludes_of_parent (cube : List (Literal Nat)) (h : coveredByParent cube = true) :
    ExcludesCube counterexampleCNF cube := by
  unfold coveredByParent at h
  obtain ⟨prefix, hp, hall⟩ := List.any_eq_true.mp h
  apply ParentCover.excludes_of_prefix cube prefix hp
  intro l hl
  have hc := List.all_eq_true.mp hall l hl
  simpa using hc

/-- Keep only leaves not excluded by either the exact leaf assembly or a parent certificate. -/
def remainingGuards : List (List (Literal Nat)) :=
  (historicalTree.guards []).filter
    (fun cube => decide (cube ∉ ComposedV2.certifiedGuards) && !(coveredByParent cube))

theorem unsat_of_explicit_remaining
    (remaining : ∀ cube ∈ remainingGuards, ExcludesCube counterexampleCNF cube) :
    counterexampleCNF.Unsat := by
  apply ComposedV2.unsat_of_remaining
  intro cube htree hnot
  cases hp : coveredByParent cube with
  | true => exact excludes_of_parent cube hp
  | false =>
    apply remaining cube
    simp [remainingGuards, htree, hnot, hp]

end Green17Bridge.Historical.ComposedV3
#print axioms Green17Bridge.Historical.ComposedV3.excludes_of_parent
#print axioms Green17Bridge.Historical.ComposedV3.unsat_of_explicit_remaining
