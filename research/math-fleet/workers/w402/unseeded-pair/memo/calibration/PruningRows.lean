import TargetPruning

/-! Compare the existing row lookup with a finite table of the same neighbor lists. -/
namespace W402.PruningRows

def original (size : Nat) (known : Nat → Nat) (vertex : Nat) : List Nat :=
  if vertex < size then
    (List.range size).filter (fun target => (known vertex).testBit target)
  else []

def cached (size : Nat) (known : Nat → Nat) : Nat → List Nat :=
  let rows := (List.range size).map (original size known)
  fun vertex => (rows[vertex]?).getD []

theorem cached_eq (size : Nat) (known : Nat → Nat) :
    cached size known = original size known := by
  funext vertex
  unfold cached
  rw [List.getElem?_map]
  by_cases inside : vertex < size
  · rw [List.getElem?_range inside]
    rfl
  · rw [List.getElem?_eq_none (by simpa using Nat.le_of_not_lt inside)]
    change [] = original size known vertex
    rw [original, if_neg inside]

theorem pruning_eq (size : Nat) (known : Nat → Nat) (start targets : Nat) :
    W402.EndpointMasks.pruneCycles (cached size known) start targets =
      W402.EndpointMasks.pruneCycles (original size known) start targets := by
  rw [cached_eq]

end W402.PruningRows

#print axioms W402.PruningRows.cached_eq
#print axioms W402.PruningRows.pruning_eq
