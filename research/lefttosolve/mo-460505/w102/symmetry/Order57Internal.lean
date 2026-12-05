prelude
import Init.Data.List.Range
import Init.Data.List.Lemmas
import Init.Data.Nat.Div.Basic

/-! Every internal line in the distinguished 19-cycle can be normalized
to {0,1,a}. The plane containing the cycle {1,7,11} through zero includes
at most one other C3-cycle. The certificate shows that its O-intersection
would fail to be closed, or that two forced triples repeat a pair. -/
namespace MO460505.Order57Internal

def orbit (x : Nat) := [x, (7*x)%19, (11*x)%19]

def crossing (a extra code : Nat) : Bool :=
  let set := [0,1,7,11] ++ orbit extra
  let r := [1,7,11][code/19]?.getD 0
  let d := code%19
  let line := [d, (d+r)%19, (d+r*a)%19]
  r != 0 && (line.filter set.contains).length == 2

def rejects (a : Nat) (witnesses : List Nat) : Bool :=
  if witnesses.isEmpty then
    let l := [0,1,a]
    let rot := [0,7,(7*a)%19]
    (l.filter rot.contains).length == 2
  else
    let options := [1,2,4,5,8,10]
    witnesses.length == 6 && (options.zip witnesses).all (fun k => crossing a k.1 k.2)

def tables : List (List Nat) := [
  [0,2,0,0,0,0],
  [0,1,0,0,0,0],
  [0,0,3,0,0,0],
  [0,0,0,6,0,0],
  [0,0,1,0,0,0],
  [],
  [0,0,0,0,7,0],
  [0,0,6,0,0,0],
  [0,0,0,0,0,1],
  [],
  [0,0,0,0,6,0],
  [0,0,0,0,0,6],
  [0,1,0,0,0,0],
  [0,0,0,0,0,10],
  [0,0,0,1,0,0],
  [0,0,0,7,0,0],
  [0,0,0,0,1,0]]

def visit (a : Nat) : List (List Nat) → Bool
  | [] => true
  | row :: rest => rejects a row && visit (a+1) rest

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem all_normalized_triples : (tables.length == 17 && visit 2 tables) = true := by decide

#print axioms all_normalized_triples
end MO460505.Order57Internal
