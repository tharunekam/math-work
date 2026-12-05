module
prelude
public import FrontierCachedSearch

@[expose] public section
namespace Erdos41.FrontierCachedSplit

/-- Combine independent branch certificates. The coverage test considers
every available one-copy candidate and discharges the two-copy collisions. -/
theorem children (ceiling : Nat) (d : Nat → Nat) (k depth : Nat) (r kids : List Nat)
    (rowCap : r.all (fun a => decide (a≤ceiling))=true)
    (kidCap : kids.all (fun a => decide (a≤ceiling))=true)
    (cover : FrontierSearch.allBits (fun x =>
      (FrontierExactBitset.twiceMask r).testBit (2*x) || kids.contains x)
      ((d (depth+1)).log2+1) 0 (FrontierSearch.available FrontierBitset.blocked (d (depth+1)) r)=true)
    (dead : kids.all (fun x => FrontierCachedSearch.run ceiling d k (depth+1) (x::r))=true) :
    FrontierCachedSearch.run ceiling d (k+1) depth r=true := by
  have old (a : Nat) (ha : a∈r) : a≤ceiling := of_decide_eq_true (List.all_eq_true.mp rowCap a ha)
  rw [FrontierCachedSearch.run_eq _ _ _ _ _ old]
  apply FrontierCandidates.children_empty d k depth r kids cover
  apply List.all_eq_true.mpr
  intro x hx
  have xc : x≤ceiling := of_decide_eq_true (List.all_eq_true.mp kidCap x hx)
  have bound (a : Nat) (ha : a∈x::r) : a≤ceiling := by
    rcases List.mem_cons.mp ha with rfl|ha
    · exact xc
    · exact old a ha
  simpa only [FrontierCachedSearch.run_eq ceiling d k (depth+1) (x::r) bound] using
    List.all_eq_true.mp dead x hx

end Erdos41.FrontierCachedSplit
#print axioms Erdos41.FrontierCachedSplit.children
