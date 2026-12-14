import PureNumericDefault

/-!
# Exact ordered charge-floor aggregation

Original numerical verifier: witeg4, d425, ced9, and the inherited contributors.
Streaming accumulator bridge: sess-20261214-0558-9464.

The accumulator keeps one entry per original tag, in the original order.
In particular, duplicate tags are preserved. All equalities below hold for
arbitrary inputs and identify literal natural-number floors.
-/

namespace E1052Session9464.Streaming

open WitegForest WitegRejectedHorizon WitegStrictPools

/-- Process one original candidate. The strict walker forces the returned
accumulator before proceeding to the next candidate. -/
def floorStep (tags : List Nat) (floors : List Pair) (candidate : Pair) : List Pair :=
  forceNat candidate.1 fun p =>
    forceNat candidate.2 fun d =>
      if 1 < d then
        forceNat (leastTag d tags) fun tag =>
          floors.map fun entry =>
            (entry.1, updateFloor entry.1 entry.2 (p, tag))
      else floors

theorem floorStep_eq (tags : List Nat) (floors : List Pair) (candidate : Pair) :
    floorStep tags floors candidate =
      if 1 < candidate.2 then
        floors.map fun entry =>
          (entry.1, updateFloor entry.1 entry.2
            (candidate.1, leastTag candidate.2 tags))
      else floors := by
  simp only [floorStep, forceNat_eq]

/-- The update acts independently on each tag, retaining its position and
multiplicity in the accumulator. -/
theorem floorStep_map (tags qs : List Nat) (base : Nat → Nat) (p d : Nat) :
    floorStep tags (qs.map fun q => (q, base q)) (p, d) =
      if 1 < d then
        qs.map fun q => (q, updateFloor q (base q) (p, leastTag d tags))
      else qs.map fun q => (q, base q) := by
  by_cases h : 1 < d
  · simp only [floorStep_eq, h, if_true, List.map_map, Function.comp_def]
  · simp only [floorStep_eq, h, if_false]

/-- Folding the ordered accumulator is exactly the original charged-list
computation at every tag. No sortedness, uniqueness, or positivity assumption
is used. -/
theorem floorFold_eq (tags qs : List Nat) (xs : List Pair) (base : Nat → Nat) :
    xs.foldl (floorStep tags) (qs.map fun q => (q, base q)) =
      qs.map fun q => (q, floorFrom q (base q) (charges tags xs)) := by
  induction xs generalizing base with
  | nil => rfl
  | cons candidate xs ih =>
      rcases candidate with ⟨p, d⟩
      rw [List.foldl_cons, floorStep_map]
      by_cases h : 1 < d
      · rw [if_pos h, ih]
        simp only [charges, List.filterMap_cons, h, if_true,
          floorFrom, List.foldl_cons]
      · rw [if_neg h, ih]
        simp only [charges, List.filterMap_cons, h, if_false]

end E1052Session9464.Streaming
