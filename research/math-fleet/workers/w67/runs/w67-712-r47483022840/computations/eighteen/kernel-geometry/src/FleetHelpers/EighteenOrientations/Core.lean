prelude
import Init.Core
import Init.Data.Array.Basic
import Init.Data.List.Range
import Init.Data.Nat.Bitwise.Basic

/-! Finite certificates on the directed representatives of the eighteen-colour equality stratum. -/
namespace FleetHelpers.EighteenOrientations

noncomputable section

set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

abbrev Word := Array Nat
def indices : List Nat := List.range 18

def triples : List (Nat × Nat × Nat) := indices.flatMap fun i =>
  (indices.filter (fun j => i < j)).flatMap fun j =>
    (indices.filter (fun k => j < k)).map fun k => (i,j,k)

def row (r : Word) (i : Nat) : Nat := r[i]?.getD 0

def arc (r : Word) (i j : Nat) : Bool := (row r i).testBit j

def ordinary (pairs : Word) (i j k : Nat) : Bool := (row pairs (18*i+j)).testBit k

def onThree (r : Word) (i j k : Nat) : Bool :=
  let a := arc r i j
  let b := arc r j i
  let c := arc r i k
  let d := arc r k i
  let e := arc r j k
  let f := arc r k j
  !(a && c || b && e || d && f) && (a || b || c || d) && (a || b || e || f) && (c || d || e || f)

def inside (a b : Nat) : Bool := (a &&& b) == a

def contains (blocks : Word) (i j : Nat) : Bool :=
  blocks.any fun b => b.testBit i && b.testBit j

def certify (pairs r blocks : Word) : Bool :=
  pairs.size == 324 && r.size == 18 && blocks.size == 3 &&
  blocks.all (fun b => (indices.filter (fun i => b.testBit i)).length == 6) &&
  indices.all (fun i =>
    (blocks.toList.filter (fun b => b.testBit i)).length == 1 &&
    (indices.filter (fun j => arc r i j)).length == 6 &&
    (indices.filter (fun j => arc r j i)).length == 6 &&
    indices.all (fun j =>
      !(arc r i j && arc r j i) &&
      (contains blocks i j == !(arc r i j || arc r j i)) &&
      (!contains blocks i j || blocks.all (fun b =>
        let x := row r i &&& b
        let y := row r j &&& b
        inside x y || inside y x)))) &&
  (triples.filter (fun (i,j,k) => ordinary pairs i j k)).length == 486 &&
  triples.all (fun (i,j,k) => ordinary pairs i j k == onThree r i j k)


end

end FleetHelpers.EighteenOrientations
