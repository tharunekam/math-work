import Init

namespace FleetHelpers.SignedFifteenWitness

set_option maxRecDepth 200000
set_option maxHeartbeats 0

def rows : List Nat := [6440, 6440, 6440, 18064, 8263, 18064, 6440, 8263, 18064, 8263, 8263, 22160, 18064, 6442, 8391]

def holes : List Nat := [7, 67, 69, 8197, 8257, 70, 8260, 296, 2088, 4136, 2312, 4360, 656, 1168, 1552, 16912, 17424, 2336, 4384, 1664, 17920]

def vertex : List Nat := List.range 15

def arc (i j : Nat) : Bool :=
  ((rows[i]?.getD 0) / (2 ^ j)) % 2 == 1

def hole (i j k : Nat) : Bool := holes.contains (2 ^ i + 2 ^ j + 2 ^ k)

def fork (i j k : Nat) : Bool :=
  (arc i j && arc i k) || (arc j i && arc j k) || (arc k i && arc k j)

def ordinary (i j k : Nat) : Bool := !(hole i j k || fork i j k)

def pairs : List (Nat × Nat) :=
  vertex.flatMap fun i => ((vertex.filter fun j => decide (i < j)).map fun j => (i, j))

def triples : List (Nat × Nat × Nat) :=
  pairs.flatMap fun p =>
    (vertex.filter fun k => decide (p.2 < k)).map fun k => (p.1, p.2, k)

def quads : List (Nat × Nat × Nat × Nat) :=
  triples.flatMap fun t =>
    (vertex.filter fun l => decide (t.2.2 < l)).map fun l => (t.1, t.2.1, t.2.2, l)

def ordinaryCount : Nat :=
  (triples.filter fun t => ordinary t.1 t.2.1 t.2.2).length

def arcCount : Nat :=
  (pairs.filter fun p => arc p.1 p.2 || arc p.2 p.1).length

def holeCount : Nat :=
  (triples.filter fun t => hole t.1 t.2.1 t.2.2).length

def tetrahedronFree : Bool :=
  quads.all fun q =>
    let i := q.1
    let j := q.2.1
    let k := q.2.2.1
    let l := q.2.2.2
    !(ordinary i j k && ordinary i j l && ordinary i k l && ordinary j k l)

theorem oriented :
    (vertex.all fun i => !(arc i i)) = true ∧
    (pairs.all fun p => !(arc p.1 p.2 && arc p.2 p.1)) = true := by
  decide +kernel

theorem admissible :
    (triples.all fun t => !(hole t.1 t.2.1 t.2.2 && fork t.1 t.2.1 t.2.2)) = true ∧
    tetrahedronFree = true := by
  decide +kernel

theorem counts :
    pairs.length = 105 ∧ triples.length = 455 ∧ quads.length = 1365 ∧
    ordinaryCount = 269 ∧ arcCount = 78 ∧ holeCount = 21 ∧
    ordinaryCount - holeCount = 248 := by
  decide +kernel

end FleetHelpers.SignedFifteenWitness
