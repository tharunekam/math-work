import Model10

namespace W9061608.GraphResolution.Cases10.B8

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x4a20160e04855c07,0x4c2e22180a875e07,0x3e30241204896007,0x5040321c0a8b6207,0x524228120e8d6407,0x54361c18168f6607,0x4628242220916807,0x583632302e936a07,0x413b8003,0x433b8003,0x585452504c4a9707,0x585452504c976e07,0x5854524c4a976e07,0x5854504c4a976e07,0x5452504c4a976e07,0x6f635d03,0x6f655d03,0x6b675d03,0x6f675d03,0x69615f03,0x69636103,0x5f5d02,0x656302,0x676502]
private def clauseWords1 : Array Nat := #[0x815d3b03,0x816f02,0x3b3f02,0x3b2f02,0x3b4d02,0x4b593b03,0x4d5102,0x515502,0x51531d03,0x415302,0x513302,0x501,0xf01,0x1701,0x2101,0x3a01,0xb3b02,0x133b02,0x195102,0x1d3b02,0x235302,0x293b02,0x373b02,0x3b4702]
private def clauseWords2 : Array Nat := #[0x3b5502,0x19334b03,0x19335303,0x233b5103,0x253b5303,0x2f515303,0x314b5303,0x3b4b5103,0x3b535903,0x8401,0x9601,0x864b02,0x884b02,0x8c4b02,0x8a4b02,0x8e4b02,0x904b02,0x923b5103,0x8a3b5303,0x863b5903,0x8e3b5303,0x8c3b5103,0x8c3b5903,0x86313b515305]
private def clauseWords3 : Array Nat := #[0x4a5d42525005,0x425e5d4a5205,0x8f225e5d53585107,0x4a01,0x5301,0x0]
private def clauseWords (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then clauseWords0 else clauseWords1) else (if k < 3 then clauseWords2 else clauseWords3))[i%24]?.getD 0

private def steps0 : Array Nat := #[0x800b4a5489a40f8d1829608328e6e60aaea58e26a73a0c,0x6003055752c41bc2322d295226903e2c64359030e7134d97b32350169ce950cc85012,0xe0088ce0c94731030e7935a97a80b22d61598faaa01d5432945d71ba73a10,0x320006642106145280b1ec6146158eae3724ce35b8e26b055752d29462472c2370b325484a198814e74557c02e39844c42945d207a3051d,0x64000460e269b2f770c4d7c199375142830a2958ea80b28c619a17a3ac235a5298860480260347ed095b18a9134e748c15e444b4a1c,0x62001461fc72e374a2e5d9c19908417d14ac75405966308c8f631694a913481e250ccc08b6e389ac155ba8ba963ab29cea5a54c531c]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x16,0x26,0x36,0x46,0x56,0x66,0x76,0x85,0x85,0x96,0x96,0x96,0x96,0x96,0x1,0x1,0x1,0x1,0x1,0x1,0x202,0x832,0xa42]
private def witnesses1 : Array Nat := #[0x1003,0x1093,0x207,0x207,0x207,0x1007,0x417,0x837,0xa37,0x837,0xe37,0x5a,0xfa,0x17a,0x21a,0x3aa,0x207,0x207,0x417,0x207,0x417,0x207,0x207,0x207]
private def witnesses2 : Array Nat := #[0x207,0x207,0x417,0x207,0x207,0x417,0x207,0x1007,0x207,0x22190a63a1208,0x10731483104098,0x941cc520c418,0x204a0e6290628,0x6208128398a48,0x4102507314838,0x831040941cc58,0xa4188204a0e68,0xc520c41021278,0x41020e6291238,0x849cc520c418,0xc740022191258,0xa63a00110d248,0x6208109398a48,0x838869214c18]
private def witnesses (i : Nat) : Nat :=
  let k := i/24
  (if k < 1 then witnesses0 else (if k < 2 then witnesses1 else witnesses2))[i%24]?.getD 0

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
  let word := steps (i-72)
  (unpack 15 (word%256) (word>>>8)).map decodeStep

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

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 4) ⟨decode,db i⟩

private def checkLogic (i : Nat) : Bool := Masks.checkRow (fun j => Masks.pack (db j)) i (hint i)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock0 : Masks.RangeTrue checkGeometry 0 32 :=
  Masks.of_slice (test := checkGeometry) (first := 0) (count := 32) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock1 : Masks.RangeTrue checkGeometry 32 64 :=
  Masks.of_slice (test := checkGeometry) (first := 32) (count := 32) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock2 : Masks.RangeTrue checkGeometry 64 72 :=
  Masks.of_slice (test := checkGeometry) (first := 64) (count := 8) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 72 78 :=
  Masks.of_slice (test := checkLogic) (first := 72) (count := 6) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 10 decode choices 4 :=
  EndpointCases.branch_from_blocks decode choices 4 db hint why 72 77 (by decide +kernel)
    (Masks.join checkGeometryBlock0 (Masks.join checkGeometryBlock1 checkGeometryBlock2))
    checkLogicBlock0

end W9061608.GraphResolution.Cases10.B8

