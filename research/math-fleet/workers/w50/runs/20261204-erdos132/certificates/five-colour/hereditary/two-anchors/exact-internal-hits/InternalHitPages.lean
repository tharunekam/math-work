import ExactInternalRows
namespace Erdos132.ExactInternalRows
open Erdos132.CircleSpokeTable

def page (s : Row) (lo count : Nat) : Bool :=
  let points:=sites s
  let flags:=oldFlags s
  let roots:=rootFlags s
  (oldCodes s).all fun d=>(List.range count).all fun j=>
    let x:=lo+j
    let y:=pinnedCode s.prime x d
    if x=1 then true else
      if (x==0 && y==0) || (roots[x]! && x*y%s.prime==1) then true else
        decide ((points.countP (fun q=>flags[lengthCode s.prime x y q.1 q.2]!))≤s.upper)

theorem from_page (s : Row) (lo count : Nat) (pass : page s lo count=true)
    {d x : Nat} (hd : d∈oldCodes s) (lower : lo≤x) (upper : x<lo+count) :
    boundAt s d x=true := by
  have row:=List.all_eq_true.mp pass d hd
  have cell:=List.all_eq_true.mp row (x-lo) (List.mem_range.mpr (by omega))
  change boundAt s d (lo+(x-lo))=true at cell
  simpa only [Nat.add_sub_of_le lower] using cell

theorem certify (s : Row) (param : validParameters s=true) (card : cardinalities s=true)
    (tested : ∀d∈oldCodes s,∀x<s.prime,boundAt s d x=true) : certified s=true := by
  apply Bool.and_eq_true_iff.mpr
  refine ⟨Bool.and_eq_true_iff.mpr ⟨param,?_⟩,card⟩
  exact List.all_eq_true.mpr (fun d hd=>List.all_eq_true.mpr
    (fun x hx=>tested d hd x (List.mem_range.mp hx)))

end Erdos132.ExactInternalRows
#print axioms Erdos132.ExactInternalRows.from_page
#print axioms Erdos132.ExactInternalRows.certify
