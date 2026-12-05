import FactorCuts

/-! Parity of the two sides of a cut in a finite graph of even degrees. -/
namespace Ramsey552.EvenPorts
open Ramsey552.FiniteRestore Ramsey552.CountInvariance Ramsey552.TerminalCounting
open Ramsey552.GadgetCardinality Ramsey552.RestoreCases

variable {V P Q : Type}

/-- Reversing every oriented half-edge preserves the sum of any finite weight. -/
theorem reverse_sum (G : Gadget V P Q) (ps : Enumeration P) (w : P→Nat) :
    sumOn ps.elems w=sumOn ps.elems (fun p=>w (G.opposite p)) := by
  apply sumImage ps ps G.opposite
  · intro a b h; simpa only [G.involution] using congrArg G.opposite h
  · intro p none; exact False.elim (none ⟨G.opposite p,G.involution p⟩)

private theorem index_injective (ps : Enumeration P) [DecidableEq P] {p q : P}
    (eq : ps.elems.idxOf p=ps.elems.idxOf q) : p=q := by
  have hp := List.idxOf_lt_length_iff.mpr (ps.covers p)
  have hq := List.idxOf_lt_length_iff.mpr (ps.covers q)
  calc
    p = ps.elems[ps.elems.idxOf p] := (List.getElem_idxOf hp).symm
    _ = ps.elems[ps.elems.idxOf q] := by simp only [eq]
    _ = q := List.getElem_idxOf hq

/-- A reversal-invariant set has even cardinality because reversal is a fixed-point-free involution. -/
theorem paired_even (G : Gadget V P Q) (ps : Enumeration P) (take : P→Prop)
    (stable : ∀p,take (G.opposite p) ↔ take p) : num ps.elems take%2=0 := by
  classical
  let before := fun p => ps.elems.idxOf p < ps.elems.idxOf (G.opposite p)
  let selected := fun p => if take p ∧ before p then 1 else 0
  have atMost (p : P) : ps.elems.idxOf p ≠ ps.elems.idxOf (G.opposite p) := by
    intro eq
    exact G.external p ((congrArg G.atPort (index_injective ps eq)).symm)
  have pair (p : P) : (if take p then 1 else 0 : Nat) = selected p+selected (G.opposite p) := by
    have diff := atMost p
    by_cases keep : take p <;> by_cases order : before p
    · have rev : ¬before (G.opposite p) := by simpa only [before,G.involution] using Nat.not_lt_of_ge (Nat.le_of_lt order)
      simp [selected,keep,(stable p).mpr keep,order,rev]
    · have rev : before (G.opposite p) := by simp only [before,G.involution];dsimp [before] at order;omega
      simp [selected,keep,(stable p).mpr keep,order,rev]
    · have rev : ¬take (G.opposite p) := fun h => keep ((stable p).mp h)
      simp [selected,keep,rev]
    · have rev : ¬take (G.opposite p) := fun h => keep ((stable p).mp h)
      simp [selected,keep,rev]
  have reverse := reverse_sum G ps selected
  unfold num
  rw [sumCongr ps.elems _ _ (fun p _=>pair p),sumAdd]
  omega

private theorem weighted_even (vs : List V) (keep : V→Prop) (degree : V→Nat)
    (ev : ∀v,degree v%2=0) : weighted vs keep degree%2=0 := by
  classical
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    change ((if keep v then degree v else 0)+weighted vs keep degree)%2=0
    by_cases h : keep v <;> simp only [h,if_true,if_false] <;> have hv:=ev v <;> omega

/-- If every boundary edge of a vertex class goes to exactly one of S and T, the numbers
of edges to the two sides have the same parity. No connectivity or simplicity is needed. -/
theorem boundary_parity [DecidableEq V] (G : Gadget V P Q) (vs : Enumeration V) (ps : Enumeration P)
    (keep left right : V→Prop) (degrees : ∀v,pop G.atPort v ps.elems%2=0)
    (classify : ∀p,keep (G.atPort p) →
      (keep (G.atPort (G.opposite p)) ↔ ¬left (G.atPort (G.opposite p)) ∧ ¬right (G.atPort (G.opposite p))))
    (disjoint : ∀v,¬(left v ∧ right v)) :
    num ps.elems (fun p=>keep (G.atPort p) ∧ left (G.atPort (G.opposite p)))%2 =
    num ps.elems (fun p=>keep (G.atPort p) ∧ right (G.atPort (G.opposite p)))%2 := by
  classical
  let internal := fun p => keep (G.atPort p) ∧ keep (G.atPort (G.opposite p))
  let ls := fun p => keep (G.atPort p) ∧ left (G.atPort (G.opposite p))
  let rs := fun p => keep (G.atPort p) ∧ right (G.atPort (G.opposite p))
  have ev := paired_even G ps internal (fun p => by simp only [internal,G.involution,and_comm])
  have whole := weighted_even vs.elems keep (fun v=>pop G.atPort v ps.elems) degrees
  rw [ownerSum vs ps.elems G.atPort keep] at whole
  have part : num ps.elems (fun p=>keep (G.atPort p)) = num ps.elems internal+num ps.elems ls+num ps.elems rs := by
    unfold num;rw [← sumAdd,← sumAdd];apply sumCongr;intro p _
    by_cases base : keep (G.atPort p)
    · have equivalence := classify p base
      have exc := disjoint (G.atPort (G.opposite p))
      by_cases l : left (G.atPort (G.opposite p)) <;> by_cases r : right (G.atPort (G.opposite p)) <;>
        simp_all [internal,ls,rs]
    · simp [base,internal,ls,rs]
  change num ps.elems ls%2=num ps.elems rs%2
  omega

#print axioms reverse_sum
#print axioms paired_even
#print axioms boundary_parity
end Ramsey552.EvenPorts
