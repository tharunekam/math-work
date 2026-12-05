import NeighborLocal

namespace W402

/-- Vertices that can reach the proposed closing vertex in exactly a given number
of steps, while using that vertex only at the end. Walks may repeat other vertices. -/
def closingLayers (old : Array (List ℕ)) (last : ℕ) : ℕ → Array ℕ
  | 0 => #[2^last]
  | depth+1 =>
    let layers := closingLayers old last depth
    let previous := layers[depth]?.getD 0
    let next := (List.range old.size).foldl (fun mask u =>
      if u ≠ last ∧ (old[u]?.getD []).any (fun v => previous.testBit v) then mask + 2^u else mask) 0
    layers.push next

/-- Return the first simple path with the specified number of internal vertices.
The reachability masks prune branches that cannot attain the exact length. -/
def findClosingPath (old : Array (List ℕ)) (layers : Array ℕ) (last : ℕ) :
    ℕ → ℕ → List ℕ → Option (List ℕ)
  | 0, u, reversed =>
    if (old[u]?.getD []).contains last then some (reversed.reverse ++ [last]) else none
  | left+1, u, reversed =>
    let reachable := layers[left+1]?.getD 0
    (old[u]?.getD []).findSome? fun v =>
      if v ≠ last ∧ v ∉ reversed ∧ reachable.testBit v then
        findClosingPath old layers last left v (v::reversed)
      else none

def searchClosingCycle (old : Array (List ℕ)) (pivot last steps : ℕ) : Outcome × LocalWitness :=
  let path := findClosingPath old (closingLayers old last steps) last steps pivot [pivot]
  (.ring pivot last (path.getD []),.ordinary .none)

def ranklessResidual (idx pivot j : ℕ) (old : Array (List ℕ)) (bits : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  if bits%2 = 0 then (searchClosingCycle old pivot j 6,bits/2)
  else if bits%8 = 3 then (searchClosingCycle old pivot j 14,bits/8)
  else neighborResidual idx pivot j (fun u => old[u]?.getD []) bits

def ranklessActions (idx pivot : ℕ) (old : Array (List ℕ)) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then
      (.previous 0,.ordinary .none)::ranklessActions idx pivot old seen count (j+1) bits
    else
      match forcedLocal old pivot j with
      | some act => act::ranklessActions idx pivot old seen count (j+1) bits
      | none =>
        let (act,rest) := ranklessResidual idx pivot j old bits
        act::ranklessActions idx pivot old seen count (j+1) rest

/-- The output consists entirely of ordinary witnesses rechecked by guardedRowValid. -/
def decodeRanklessCell (bound idx basis : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let fields := compactGraphField basis (n*(n-1)/2) (tail/2^(5*count))
  let actions := ranklessActions idx pivot (maskNeighborhoods n fields.1) seen
    (n+(if n < bound then 1 else 0)) 0 fields.2
  (⟨n,unpackEdges fields.1 n,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end W402
