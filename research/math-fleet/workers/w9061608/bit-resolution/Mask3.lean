import GraphAudit

namespace W9061608.GraphResolution.BitPath3

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x9502,0x2a802,0x32c02,0x352503,0x1401,0x1801,0x0]
private def clauseWords (i : Nat) : Nat := clauseWords0[i]?.getD 0

private def steps0 : Array Nat := #[0x604cb804289406]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x6,0x26,0x402,0x4408,0x4028]
private def witnesses (i : Nat) : Nat := witnesses0[i]?.getD 0

private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauseWords i
  (unpack 5 (c%256) (c>>>8)).map literal

private def decodeStep (raw : Nat) : Masks.Step :=
  let row := raw >>> 5
  let pivot := raw % 32
  if pivot = 0 then .clash row else if pivot%2 = 0 then .positive row (pivot/2) else .negative row (pivot/2)

private def hint (i : Nat) : List Masks.Step :=
  let word := steps (i-6)
  (unpack 8 (word%256) (word>>>8)).map decodeStep

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.two 0,.two 1,.two 2,.high 0,.high 1,.high 2,.covered 0,.covered 1,.covered 2]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def why (i : Nat) : Reason 3 :=
  let raw := witnesses i
  let u : Fin 3 := ⟨(raw/16%32)%3,Nat.mod_lt _ (by decide)⟩
  let v : Fin 3 := ⟨(raw/512%32)%3,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | 8 => .expose u (unpack 5 2 (raw/512))
  | _ => .outside u (unpack 5 2 (raw/512))

private def checkGeometry (i : Nat) : Bool := (why i).check ⟨decode,db i⟩

private def checkLogic (i : Nat) : Bool := Masks.checkRow (fun j => Masks.pack (db j)) i (hint i)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock0 : Masks.RangeTrue checkGeometry 0 6 :=
  Masks.of_slice (test := checkGeometry) (first := 0) (count := 6) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 6 7 :=
  Masks.of_slice (test := checkLogic) (first := 6) (count := 1) (by decide +kernel)

theorem graph_obstruction : LongestObstruction 3 :=
  Masks.graph_obstruction decode db hint why 6 6 (by decide +kernel)
    checkGeometryBlock0
    checkLogicBlock0

end W9061608.GraphResolution.BitPath3

