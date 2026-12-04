import BandProduct

set_option maxHeartbeats 150000


/-! An indexed obstruction to traversing an added band at zero hole cost. -/
namespace CapDP.BandZero
open CapDP.GeometryTransfer CapDP.BitTransfer CapDP.SymbolicImage
open CapDP.BandRun CapDP.BandProduct

structure RowsAt where
  count : Nat
  level : Nat → Nat
  states : Nat → List Carry

def candidates (ordinary : List Bits) (remaining : Nat) : List Bits :=
  if 3≤remaining then ordinary else [pack emptyGroup]

def supplied (h : Nat) (ordinary : List Bits) : Bool :=
  (enumerate (tilesAt h)).all (fun g => decide (g∈ordinary))

theorem covers {h : Nat} {ordinary : List Bits} (full : supplied h ordinary=true)
    {c remaining : Nat} (width : c+remaining=33) {g : Bits}
    (member : g∈enumerate (columnTiles 33 h c)) : g∈candidates ordinary remaining := by
  by_cases room : 3≤remaining
  · have fit : c+3≤33 := by omega
    rw [columnTiles,if_pos fit] at member
    rw [candidates,if_pos room]
    exact of_decide_eq_true (List.all_eq_true.mp full g member)
  · have short : ¬c+3≤33 := by omega
    simpa only [candidates,if_neg room,columnTiles,if_neg short,enumerate] using member

def row (tab : RowsAt) (child : Children) (h : Nat) (ordinary : List Bits) (src : Nat) : Bool :=
  (tab.states src).all fun s =>
    if tab.level src=0 then decide (src≠1 ∨ s≠⟨0,0⟩) else
      (List.finRange 4).all fun p =>
        let a := child src p
        if a=0 then true else
          (candidates ordinary (tab.level src)).all fun g =>
            if clear s g p then
              if (unfilledRows h (filled s g p)).card≤0 then
                decide (a<tab.count ∧ tab.level a+1=tab.level src ∧ takeStep s g∈tab.states a)
              else true
            else true

def allRows (tab : RowsAt) (child : Children) (h : Nat) (ordinary : List Bits) : Bool :=
  (List.range tab.count).all (row tab child h ordinary)

/-- Every zero-cost product subproblem certified by the rows evaluates to true.
The ordinary group table can include redundant groups. -/
theorem gives_check {tab : RowsAt} {child : Children} (dead : ∀ d, child 0 d=0)
    {h : Nat} {ordinary : List Bits} (full : supplied h ordinary=true)
    (rows : allRows tab child h ordinary=true) {n c src : Nat} {s : Carry}
    (width : c+n=33) (depth : tab.level src=n) (bound : src<tab.count)
    (member : s∈tab.states src) : check child child h n c src 0 s 0=true := by
  induction n generalizing c src s with
  | zero =>
    have all := List.all_eq_true.mp rows src (List.mem_range.mpr bound)
    have localRow := List.all_eq_true.mp all s member
    change (if tab.level src=0 then decide (src≠1 ∨ s≠⟨0,0⟩) else _)=true at localRow
    rw [if_pos depth] at localRow
    change decide (src≠1 ∨ s≠⟨0,0⟩ ∨ 0≠0 ∨ 0=1)=true
    apply decide_eq_true
    rcases of_decide_eq_true localRow with a|b
    · exact Or.inl a
    · exact Or.inr (Or.inl b)
  | succ n ih =>
    have all := List.all_eq_true.mp rows src (List.mem_range.mpr bound)
    have localRow := List.all_eq_true.mp all s member
    have nonzero : tab.level src≠0 := by omega
    simp only [if_neg nonzero] at localRow
    rw [check]
    split
    · rfl
    · apply List.all_eq_true.mpr
      intro p hp
      by_cases empty : child src p=0
      · simp only [if_pos empty]
      simp only [if_neg empty]
      have digit := List.all_eq_true.mp localRow p hp
      simp only [if_neg empty] at digit
      apply List.all_eq_true.mpr
      intro g hg
      have supply := covers full width hg
      rw [←depth] at supply
      have next := List.all_eq_true.mp digit g supply
      by_cases clearHere : clear s g p
      · simp only [if_pos clearHere] at next ⊢
        by_cases paid : (unfilledRows h (filled s g p)).card≤0
        · simp only [if_pos paid] at next ⊢
          obtain ⟨childBound,low,inside⟩ := of_decide_eq_true next
          rw [dead,Nat.zero_sub]
          exact ih (by omega) (by omega) childBound inside
        · simp only [if_neg paid]
      · simp only [if_neg clearHere]

end CapDP.BandZero
