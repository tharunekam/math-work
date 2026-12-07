module
prelude
public import GapCopyFiniteRows
public import ForwardAnchorBands

@[expose] public section
namespace Erdos41.UnfoldedGapDictionary
open Set PositiveGapWord

abbrev Explains (A : Set Nat) := GapCopyFiniteRows.Explains (fun x => x∈A)

theorem finite (A : Set Nat) (B : UnfoldedMixedShellCharge.Condition A)
    (L h : Nat) (shifts : List Int) (errors : List Edge)
    (k : shifts.length≤h) (q : errors.length≤h^2)
    (cover : Explains A L shifts errors) : (A∩Icc 1 L).ncard≤4*h+1 := by
  let S := ForwardAnchorBands.sites A L
  rw [← ForwardAnchorBands.card A L]
  have val (x : Nat) (hx : x∈S.toList) := (ForwardAnchorBands.member A L x).mp (Finset.mem_toList.mp hx)
  have bound := GapCopyFiniteRows.bound (fun x => x∈A) (UnfoldedMixedShellCharge.unique A B)
    L h shifts errors k q cover S.toList S.nodup_toList val
  simpa only [Finset.length_toList] using bound

end Erdos41.UnfoldedGapDictionary
#print axioms Erdos41.UnfoldedGapDictionary.finite
