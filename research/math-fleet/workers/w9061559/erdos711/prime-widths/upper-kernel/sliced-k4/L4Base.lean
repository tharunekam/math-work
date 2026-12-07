prelude

import FastTree

import NarrowGeom

namespace PrimeWidth.NumericReplay4

open PrimeWidth.Hall PrimeWidth.NarrowData

set_option maxRecDepth 20000

set_option maxHeartbeats 0

abbrev measure := lowerCount 111 4

abbrev join (x y : Nat) := x ||| y

theorem chain {target : Nat} {row : List Nat} {rest : List (List Nat)}
    {front next : List (Nat × Nat)} {later : List (List (Nat × Nat))}
    (ok : front.all (checkedCell join measure target rest.length row next) = true)
    (tail : verifyLayers join measure target rest next later=true) :
    verifyLayers join measure target (row::rest) front (next::later) = true :=
  Bool.and_eq_true_iff.mpr ⟨ok,tail⟩

end PrimeWidth.NumericReplay4
