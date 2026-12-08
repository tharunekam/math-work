import Model18

namespace W9061608.GraphResolution.Cases18.B0

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x224f25c2790c702e12874200b038097d0e,0x501,0xf01,0x1701,0x2101,0x3b01,0x4b01,0x5d01,0x7101,0x8701,0x9f01,0xb901,0xf301,0x11301,0x17c01,0x0]
private def clauseWords (i : Nat) : Nat := clauseWords0[i]?.getD 0

private def steps0 : Array Nat := #[0x6c4d8f35ae549f4a1d0713974c4b28ec821185c40f0815d7c0f]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x5a,0xfa,0x17a,0x21a,0x3ba,0x4ba,0x5da,0x71a,0x87a,0x9fa,0xb9a,0xf3a,0x113a,0x22190a63a12a5b1ae7c2208]
private def witnesses (i : Nat) : Nat := witnesses0[i]?.getD 0

private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauseWords i
  (unpack 9 (c%256) (c>>>8)).map literal

private def decodeStep (raw : Nat) : Masks.Step :=
  let row := raw >>> 9
  let pivot := raw % 512
  if pivot = 0 then .clash row else if pivot%2 = 0 then .positive row (pivot/2) else .negative row (pivot/2)

private def hint (i : Nat) : List Masks.Step :=
  let word := steps (i-15)
  (unpack 14 (word%256) (word>>>8)).map decodeStep

private def why (i : Nat) : EndpointCases.Justification 18 :=
  let raw := witnesses i
  let u : Fin 18 := ⟨(raw/16%32)%18,Nat.mod_lt _ (by decide)⟩
  let v : Fin 18 := ⟨(raw/512%32)%18,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .graph (.absent u v)
  | 1 => .graph (.three)
  | 2 => .graph (.adjacent u v)
  | 3 => .graph (.near u v)
  | 4 => .graph (.independent u v)
  | 5 => .graph (.over u)
  | 6 => .graph (.short u)
  | 7 => .graph (.cycle u v)
  | 8 => .graph (.expose u (unpack 5 17 (raw/512)))
  | 9 => .graph (.outside u (unpack 5 17 (raw/512)))
  | _ => .assumption (literal (raw/16))

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 13) ⟨decode,db i⟩

private def checkLogic (i : Nat) : Bool := Masks.checkRow (fun j => Masks.pack (db j)) i (hint i)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock0 : Masks.RangeTrue checkGeometry 0 15 :=
  Masks.of_slice (test := checkGeometry) (first := 0) (count := 15) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 15 16 :=
  Masks.of_slice (test := checkLogic) (first := 15) (count := 1) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 18 decode choices 13 :=
  EndpointCases.branch_from_blocks decode choices 13 db hint why 15 15 (by decide +kernel)
    checkGeometryBlock0
    checkLogicBlock0

end W9061608.GraphResolution.Cases18.B0

