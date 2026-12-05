import PackedRing
import LocalDegree

namespace W402

/-- Distance witnesses and full degree-three neighborhoods share the ordinary
cycle and subgraph encodings. Every decoded result is checked by localOK. -/
def decodeLocalAction (idx n pivot j : ℕ) (E : EdgeList) (code : ℕ) :
    (Outcome × LocalWitness) × ℕ :=
  let tag := code%8
  let payload := code/8
  let size := max n (j+1)
  let updated := (pivot,j)::E
  if tag < 5 then
    let (base,rest) := decodeRingAction idx n pivot j E code
    ((base.1,.ordinary .none),rest)
  else if tag = 5 then
    let m := payload%2
    let guard : LocalWitness :=
      match crowdedAt size updated m with
      | .crowd m u v w => .ordinary (.crowd m u v w)
      | _ => .ordinary .none
    ((.previous 0,guard),payload/2)
  else if tag = 6 then
    let length := payload%32
    let (rank,rest) := variableField (payload/32)
    let route := unpackPath updated size 1 (length-2) rank 0 [0]
    ((.previous 0,.ordinary (.route route.tail)),rest)
  else
    let center := payload%32
    let mark := if edgeBit updated 0 center then 0 else 1
    let guard : LocalWitness :=
      match (List.range size).filter (fun v => edgeBit updated center v) with
      | u::v::w::z::_ => .full mark center u v w z
      | _ => .ordinary .none
    ((.previous 0,guard),payload/32)

def decodeLocalActions (idx n pivot : ℕ) (E : EdgeList) (seen : List ℕ) :
    ℕ → ℕ → ℕ → List (Outcome × LocalWitness)
  | 0, _, _ => []
  | count+1, j, bits =>
    if j = pivot ∨ j ∈ seen then (.previous 0,.ordinary .none)::decodeLocalActions idx n pivot E seen count (j+1) bits
    else
      let (act,rest) := decodeLocalAction idx n pivot j E bits
      act :: decodeLocalActions idx n pivot E seen count (j+1) rest

def decodeLocalCell (bound idx : ℕ) (text : String) : SearchRow × List LocalWitness :=
  let bits := readWord text
  let n := bits%32
  let pivot := (bits/32)%32
  let count := (bits/1024)%4
  let tail := bits/4096
  let seen := (List.range count).map fun j => (tail/2^(5*j))%32
  let graphData := tail/2^(5*count)
  let graphWidth := n*(n-1)/2
  let E := unpackEdges (graphData%(2^graphWidth)) n
  let countActions := n + (if n < bound then 1 else 0)
  let actions := decodeLocalActions idx n pivot E seen countActions 0 (graphData/2^graphWidth)
  (⟨n,E,pivot,seen,actions.map Prod.fst⟩,actions.map Prod.snd)

end W402
