import Model10

namespace W9061608.GraphResolution.Cases10.B0

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x4a3a20160e048507,0x501,0xf01,0x1701,0x2101,0x3b01,0x4b01,0x8401,0x0]
private def clauseWords (i : Nat) : Nat := clauseWords0[i]?.getD 0

private def steps0 : Array Nat := #[0x64b53b42131720f10578408]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x5a,0xfa,0x17a,0x21a,0x3ba,0x4ba,0x22190a63a1208]
private def witnesses (i : Nat) : Nat := witnesses0[i]?.getD 0

private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauseWords i
  (unpack 8 (c%256) (c>>>8)).map literal

private def decodeStep (raw : Nat) : Masks.Step :=
  let row := raw >>> 8
  let pivot := raw % 256
  if pivot = 0 then .clash row else if pivot%2 = 0 then .positive row (pivot/2) else .negative row (pivot/2)

private def hint (i : Nat) : List Masks.Step :=
  let word := steps (i-8)
  (unpack 12 (word%256) (word>>>8)).map decodeStep

private def why (i : Nat) : EndpointCases.Justification 10 :=
  let raw := witnesses i
  let u : Fin 10 := ⟨(raw/16%32)%10,Nat.mod_lt _ (by decide)⟩
  let v : Fin 10 := ⟨(raw/512%32)%10,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .graph (.absent u v)
  | 1 => .graph (.three)
  | 2 => .graph (.adjacent u v)
  | 3 => .graph (.near u v)
  | 4 => .graph (.independent u v)
  | 5 => .graph (.over u)
  | 6 => .graph (.short u)
  | 7 => .graph (.cycle u v)
  | 8 => .graph (.expose u (unpack 5 9 (raw/512)))
  | 9 => .graph (.outside u (unpack 5 9 (raw/512)))
  | _ => .assumption (literal (raw/16))

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 6) ⟨decode,db i⟩

private def checkLogic (i : Nat) : Bool := Masks.checkRow (fun j => Masks.pack (db j)) i (hint i)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock0 : Masks.RangeTrue checkGeometry 0 8 :=
  Masks.of_slice (test := checkGeometry) (first := 0) (count := 8) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 8 9 :=
  Masks.of_slice (test := checkLogic) (first := 8) (count := 1) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 10 decode choices 6 :=
  EndpointCases.branch_from_blocks decode choices 6 db hint why 8 8 (by decide +kernel)
    checkGeometryBlock0
    checkLogicBlock0

end W9061608.GraphResolution.Cases10.B0

