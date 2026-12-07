import PackedIndices
import IntegerHittingCore

namespace Erdos132.FiveColourPacking
open Erdos132.IntegerHitting

def slot (w : Four) : Nat → Nat
  | 0 => w.1
  | 1 => w.2.1
  | 2 => w.2.2.1
  | _ => w.2.2.2

def ceiling (d : Nat) : Nat := if d ≤ 3 then 3 else if d ≤ 4 then 4 else 5

def weights (d : Nat) : Four :=
  if d ≤ 3 then (1,15,18,23) else if d ≤ 4 then (1,24,37,41) else (1,16,66,72)

def radix (f : Expr) : Int := (f.majorant (fun _ => 1) : Int)+1

def trial (f : Expr) : Bool :=
  decide (f.width≤4 ∧ f.degree≤5) &&
    (f.integer (fun i => (radix f)^(slot (weights f.degree) i)) == 0)

end Erdos132.FiveColourPacking
