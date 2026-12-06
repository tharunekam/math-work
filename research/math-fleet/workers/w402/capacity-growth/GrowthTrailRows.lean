import TrailRows

namespace Erdos64BoundedCycles

/-- Allow a verified graph-growth obstruction in addition to the single-pass ring
and moving-edge copy tests. The extra test sees the actual extended edge list. -/
def growthTrailBranch (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance idx current parent pivot neighbor order : ℕ) (entry : Outcome × LocalWitness) : Bool :=
  extra idx neighbor order ((pivot,neighbor)::(db idx).edges) ||
    trailBranch db masks distance idx current parent pivot neighbor order entry

def growthTrailRow (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness)) : Bool :=
  let row := db idx
  decide (row.pivot < row.order ∧ row.seen.length < required row.pivot) &&
  decide (row.order+(if row.order < bound then 1 else 0) ≤ entries.length) &&
  indexedAll (fun j entry =>
    if j < row.order then
      decide (j = row.pivot ∨ j ∈ row.seen) ||
        growthTrailBranch extra db masks distance idx row.order (masks idx) row.pivot j row.order entry
    else if j = row.order then
      growthTrailBranch extra db masks distance idx row.order (masks idx) row.pivot j (row.order+1) entry
    else true) 0 entries

theorem growthTrailRow_sound (extra : ℕ → ℕ → ℕ → EdgeList → Bool) (db : ℕ → SearchRow) (masks : ℕ → ℕ)
    (witness : ℕ → ℕ → LocalWitness) (encoded : ∀ i, (db i).edges = unpackEdges (masks i) (db i).order)
    (distance bound idx : ℕ) (entries : List (Outcome × LocalWitness))
    (outcomes : (db idx).outcomes = entries.map Prod.fst)
    (witnesses : ∀ j, witness idx j = ((entries.map Prod.snd)[j]?).getD (.ordinary .none))
    (checked : growthTrailRow extra db masks distance bound idx entries = true) :
    guardedRowValid db (fun i j k E => extra i j k E || localOK distance k E (witness i j)) bound idx = true := by
  have branchValid {j k : ℕ} {entry : Outcome × LocalWitness}
      (atIndex : entries[j]? = some entry)
      (pass : growthTrailBranch extra db masks distance idx (db idx).order (masks idx) (db idx).pivot j k entry = true) :
      ((extra idx j k (((db idx).pivot,j)::(db idx).edges) ||
        localOK distance k (((db idx).pivot,j)::(db idx).edges) (witness idx j)) ||
        actionValid db idx k (((db idx).pivot,j)::(db idx).edges) ((db idx).action j)) = true := by
    have wt : witness idx j = entry.2 := by
      rw [witnesses]
      simp only [List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
    have ac : (db idx).action j = entry.1 := by
      simp only [SearchRow.action,outcomes,List.getElem?_map,atIndex,Option.map_some,Option.getD_some]
    apply Bool.or_eq_true.mpr
    rcases Bool.or_eq_true.mp pass with growth | trail
    · exact Or.inl (Bool.or_eq_true.mpr (Or.inl growth))
    · have moved := trailBranch_sound db masks _ _ _ _ _ _ _ entry trail
      rw [wt,ac,encoded idx]
      rcases Bool.or_eq_true.mp moved with localTest | actionTest
      · exact Or.inl (Bool.or_eq_true.mpr (Or.inr (by
          simpa only [augmentedMask_edges,localWith_edges] using localTest)))
      · exact Or.inr (movingAction_sound db masks encoded _ _ _ _ _ _ _ actionTest)
  simp only [growthTrailRow,Bool.and_eq_true,decide_eq_true_eq] at checked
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

#print axioms Erdos64BoundedCycles.growthTrailRow_sound
