module

prelude
public import DecimalSeedBases
import Init.Data.List.Lemmas
import Init.Data.List.Nat.Range
import Init.Omega
import Init.RCases

@[expose] public section
namespace A154258.Decimal

def thirteenSeed (s t r : Nat) : Bool :=
  ((3*(fibPair s).1+7*(fibPair s).2)%13 != 0) &&
  (((fibPair s).1+(fibPair t).1^2)%13 == r)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem thirteen_seed_table :
    (List.range 2).all (fun c =>
      (List.range 4).all (fun d =>
        (List.range 13).all (fun r =>
          (List.range 7).any (fun i =>
            (List.range 7).any (fun j => thirteenSeed (4*i+2*c) (4*j+d) r))))) = true := by
  decide

/-- Every residue has an index pair in each prescribed even ordinary and
arbitrary squared index class modulo four, with invertible 13-adic derivative. -/
theorem thirteen_cover_with_unit (c d r : Nat) (hc : c<2) (hd : d<4) (hr : r<13) :
    ∃ s t, s<28 ∧ t<28 ∧ s%4=2*c ∧ t%4=d ∧
      (3*(fibPair s).1+7*(fibPair s).2)%13≠0 ∧ ((fibPair s).1+(fibPair t).1^2)%13=r := by
  have a := List.all_eq_true.mp thirteen_seed_table c (List.mem_range.mpr hc)
  have b := List.all_eq_true.mp a d (List.mem_range.mpr hd)
  have e := List.all_eq_true.mp b r (List.mem_range.mpr hr)
  obtain ⟨i,hi,f⟩ := List.any_eq_true.mp e
  obtain ⟨j,hj,g⟩ := List.any_eq_true.mp f
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  refine ⟨4*i+2*c,4*j+d,by omega,by omega,by omega,by omega,?_⟩
  simpa [thirteenSeed] using g

end A154258.Decimal

#print axioms A154258.Decimal.thirteen_cover_with_unit
