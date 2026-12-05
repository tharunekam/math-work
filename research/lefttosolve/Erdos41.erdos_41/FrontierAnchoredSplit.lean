module
prelude
public import FrontierAnchoredPath
public import FrontierSplitting

@[expose] public section
namespace Erdos41.FrontierAnchoredSplit

def rejected (s : FrontierCachedGrid.Grid) (cap anchor x : Nat) : Bool :=
  (s.a31 >>> cap).testBit (2*x) || s.a30.testBit (3*x) || decide (x=anchor) || decide (cap<x)

/-- Cover the remaining candidates of an ordinary (non-anchor) step and
combine independently checked anchored subtrees. -/
theorem children (d : Nat → Nat) (cap anchor rank : Nat) (wanted : Nat) (rest : List Nat)
    (depth last : Nat) (off : Bool) (s : FrontierCachedGrid.Grid) (kids : List Nat)
    (ordinary : depth+1≠rank)
    (cover : FrontierSearch.allBits (fun x => rejected s cap anchor x || kids.contains x)
      ((FrontierAnchoredPath.capAt d anchor rank (depth+1)).log2+1) 0
      (FrontierSearch.available (fun _ => s.a32 >>> (2*cap))
        (FrontierAnchoredPath.capAt d anchor rank (depth+1)) [last])=true)
    (dead : kids.all (fun x => FrontierAnchoredPath.run d cap anchor rank rest (depth+1) x
      (off || decide (x≠wanted)) (FrontierCachedGrid.step s x (cap-x)))=true) :
    FrontierAnchoredPath.run d cap anchor rank (wanted::rest) depth last off s=true := by
  simp only [FrontierAnchoredPath.run,ordinary,↓reduceIte]
  apply FrontierSplitting.mono (fun x => rejected s cap anchor x || kids.contains x) _ _ _ _ _ cover
  intro x hx
  change (rejected s cap anchor x || FrontierAnchoredPath.run d cap anchor rank rest (depth+1) x
    (off || decide (x≠wanted)) (FrontierCachedGrid.step s x (cap-x)))=true
  cases r : rejected s cap anchor x with
  | true => simp
  | false =>
    have mem : x∈kids := by simpa [r] using hx
    simpa using List.all_eq_true.mp dead x mem

end Erdos41.FrontierAnchoredSplit
#print axioms Erdos41.FrontierAnchoredSplit.children
