import MovingEdgeCopies

namespace Erdos64BoundedCycles

/-- Verify a copy after clearing all individually tested edges from its fixed subgraph. -/
def movingAction (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (idx current k parent pivot neighbor : ℕ) : Outcome → Bool
  | .copy c labels =>
    decide (c < idx) && movingCopy k current parent pivot neighbor (db c).order (masks c) labels
  | other => maskedAction db masks idx current k parent pivot neighbor other

theorem movingAction_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (idx current k parent pivot neighbor : ℕ) (action : Outcome)
    (checked : movingAction db masks idx current k parent pivot neighbor action = true) :
    actionValid db idx k ((pivot,neighbor)::unpackEdges parent current) action = true := by
  cases action with
  | previous c => exact maskedAction_sound db masks encoded _ _ _ _ _ _ _ checked
  | ring u v path => exact maskedAction_sound db masks encoded _ _ _ _ _ _ _ checked
  | copy c labels =>
    simp only [movingAction,Bool.and_eq_true,decide_eq_true_eq] at checked
    simp only [actionValid,Bool.and_eq_true,decide_eq_true_eq]
    refine ⟨checked.1,?_⟩
    have embedded := movingCopy_sound k current parent pivot neighbor (masks c) (db c) labels (encoded c) checked.2
    simpa only [augmentedMask_edges,copyWith,checkedCopy] using embedded

def movingBranch (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance idx current parent pivot neighbor order : ℕ) (entry : Outcome × LocalWitness) : Bool :=
  localWith distance order (augmentedMask current parent pivot neighbor) entry.2 ||
    movingAction db masks idx current order parent pivot neighbor entry.1

def movingRow (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness)) : Bool :=
  let row := db idx
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  decide (row.order+(if row.order < bound then 1 else 0) ≤ entries.length) &&
  indexedAll (fun j entry =>
    if j < row.order then
      decide (j = row.pivot ∨ j ∈ row.seen) ||
        movingBranch db masks distance idx row.order (masks idx) row.pivot j row.order entry
    else if j = row.order then
      movingBranch db masks distance idx row.order (masks idx) row.pivot j (row.order+1) entry
    else true) 0 entries

theorem movingRow_sound (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (witness : ℕ → ℕ → LocalWitness) (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness))
    (outcomes : (db idx).outcomes = entries.map Prod.fst)
    (witnesses : ∀ j, witness idx j = ((entries.map Prod.snd)[j]?).getD (.ordinary .none))
    (checked : movingRow db masks distance bound idx entries = true) :
    guardedRowValid db (fun i j k E => localOK distance k E (witness i j)) bound idx = true := by
  have branchValid {j k : ℕ} {entry : Outcome × LocalWitness}
      (atIndex : entries[j]? = some entry)
      (pass : movingBranch db masks distance idx (db idx).order (masks idx) (db idx).pivot j k entry = true) :
      (localOK distance k (((db idx).pivot,j)::(db idx).edges) (witness idx j) ||
        actionValid db idx k (((db idx).pivot,j)::(db idx).edges) ((db idx).action j)) = true := by
    have wt : witness idx j = entry.2 := by
      rw [witnesses]
      simp only [List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
    have ac : (db idx).action j = entry.1 := by
      simp only [SearchRow.action,outcomes,List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
    rw [wt,ac,encoded idx]
    apply Bool.or_eq_true.mpr
    rcases Bool.or_eq_true.mp pass with localTest | actionTest
    · exact Or.inl (by simpa only [augmentedMask_edges,localWith_edges] using localTest)
    · exact Or.inr (movingAction_sound db masks encoded _ _ _ _ _ _ _ actionTest)
  simp only [movingRow,Bool.and_eq_true,decide_eq_true_eq] at checked
  obtain ⟨⟨shape,count⟩,verified⟩ := checked
  simp only [guardedRowValid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨shape,?_⟩,?_⟩
  · intro j member
    have old : j < (db idx).order := List.mem_range.mp member
    have inRange : j < entries.length := by omega
    have atIndex : entries[j]? = some entries[j] := List.getElem?_eq_some_iff.mpr ⟨inRange,rfl⟩
    have pass := indexedAll_get _ _ _ verified atIndex
    simp only [Nat.zero_add,if_pos old,Bool.or_eq_true] at pass
    exact Bool.or_eq_true.mpr (pass.imp id fun positive => branchValid atIndex positive)
  · apply Bool.or_eq_true.mpr
    by_cases full : bound ≤ (db idx).order
    · exact Or.inl (decide_eq_true full)
    · have smaller : (db idx).order < bound := by omega
      have inRange : (db idx).order < entries.length := by
        rw [if_pos smaller] at count
        omega
      have atIndex : entries[(db idx).order]? = some entries[(db idx).order] :=
        List.getElem?_eq_some_iff.mpr ⟨inRange,rfl⟩
      have pass := indexedAll_get _ _ _ verified atIndex
      simp only [Nat.zero_add,if_neg (Nat.lt_irrefl _),if_pos rfl,if_pos True.intro] at pass
      exact Or.inr (branchValid atIndex pass)

end Erdos64BoundedCycles

#print axioms Erdos64BoundedCycles.movingAction_sound
#print axioms Erdos64BoundedCycles.movingRow_sound
