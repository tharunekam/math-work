import CompactLocal

namespace W402

/-- The sorted neighbors of every currently named vertex. The final row checker
rechecks each returned witness against the original edge list. -/
def rowNeighborhoods (n : ℕ) (E : EdgeList) : Array (List ℕ) :=
  ((List.range n).map fun u => (List.range n).filter fun v => edgeBit E u v).toArray

def insertNeighbor (j : ℕ) : List ℕ → List ℕ
  | [] => [j]
  | x::xs =>
    if j < x then j::x::xs else if j = x then x::xs else x::insertNeighbor j xs

def saturatedMark (m : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  if m < 2 then
    match neighbors with
    | x::y::z::_ => some (.previous 0,.ordinary (.crowd m x y z))
    | _ => none
  else none

def saturatedNeighbor (c : ℕ) (neighbors : List ℕ) : Option (Outcome × LocalWitness) :=
  match neighbors with
  | x::y::z::w::_ =>
    if x < 2 then some (.previous 0,.full x c x y z w) else none
  | _ => none

def squareAcross (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := old[u]?.getD []
  let nv := old[v]?.getD []
  nu.findSome? fun a =>
    if a = v then none else
    (nv.find? fun b => decide (b ≠ u) && (old[a]?.getD []).contains b).map fun b =>
      (.ring u v [u,a,b,v],.ordinary .none)

/-- Extending one edge can overflow an endpoint degree, introduce an excessive
degree at a neighbor of an exception, or complete a square. These alternatives
need no stored path or selected endpoint. -/
def forcedLocal (old : Array (List ℕ)) (u v : ℕ) : Option (Outcome × LocalWitness) :=
  let nu := insertNeighbor v (old[u]?.getD [])
  let nv := insertNeighbor u (old[v]?.getD [])
  saturatedMark u nu <|> saturatedMark v nv <|>
    saturatedNeighbor u nu <|> saturatedNeighbor v nv <|> squareAcross old u v

def residualLocalAction (idx n pivot j : ℕ) (E : EdgeList) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  let fields : ℕ × ℕ :=
    if bits%2 = 0 then (1,bits/2)
    else if bits%8 = 1 then (4,bits/8)
    else if bits%8 = 3 then (2,bits/8)
    else if bits%8 = 5 then (3,bits/8)
    else (6,bits/8)
  decodeLocalAction idx n pivot j E (fields.1+8*fields.2)

def saturatedActions (idx n pivot : ℕ) (E : EdgeList) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::saturatedActions idx n pivot E old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::saturatedActions idx n pivot E old seen count (j+1) bits
      | none =>
        let (act,rest) := residualLocalAction idx n pivot j E bits
        act::saturatedActions idx n pivot E old seen count (j+1) rest

def decodeSaturatedCell (bound idx basis : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let fields := compactGraphField basis (n*(n-1)/2) (tail/2^(5*count))
  let E := unpackEdges fields.1 n
  let actions := saturatedActions idx n pivot E (rowNeighborhoods n E) seen
    (n+(if n < bound then 1 else 0)) 0 fields.2
  (⟨n,E,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end W402
