import Model10

namespace W9061608.GraphResolution.Cases10.B4

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x4a3a201604855c07,0x4b170f7004,0x4b3b0f7004,0x4c2e22180a875e07,0x3e30241204896007,0x5040321c0a8b6207,0x51417603,0x430f7803,0x530f7803,0x54361c18168f6607,0x55177a03,0x551d7a03,0x4628242220916807,0x37317e03,0x59317e03,0x4642403e3a956c07,0x585452504c4a9707,0x585452504c976e07,0x5852504c4a976e07,0x5452504c4a976e07,0x6d615d03,0x6f615d03,0x6f635d03,0x67615f03]
private def clauseWords1 : Array Nat := #[0x69635f03,0x6f635f03,0x6d676303,0x5f5d02,0x715f02,0x636102,0x776102,0x795d0f03,0x796302,0x7f6d02,0x716f4b03,0x7b6f5503,0x7f6f5903,0x6f6d02,0xf1302,0xf0b02,0xf1902,0x172302,0x3b2f02,0x3b4d02,0x171d0f03,0x3b410f03,0x4b510f03,0x210f02]
private def clauseWords2 : Array Nat := #[0x4b550f03,0x4b430f03,0x3b530f03,0x3b2102,0x4b593b03,0x2f2502,0x314102,0x515502,0x1d555303,0x415302,0x555902,0x475902,0x501,0xe01,0xb3b02,0xf3302,0xf3f02,0xf4d02,0x174102,0x1d3b02,0x293b02,0x2f4702,0x373b02,0x3b4702]
private def clauseWords3 : Array Nat := #[0x3b5502,0xf172f03,0xf175103,0xf1d4b03,0xf233b03,0xf235103,0xf254103,0xf254b03,0xf2f4b03,0xf314703,0xf315103,0xf374103,0xf415503,0x23414b03,0x8401,0x9601,0x8a0f02,0x944b02,0x945902,0x884b02,0x940f5103,0x8a0f5503,0x8a0f5303,0x880f5103]
private def clauseWords4 : Array Nat := #[0x860f1703,0x8e4b02,0x903b5903,0x863b5903,0x860f5103,0x8e0f5103,0x86174b03,0x860f4b03,0x880f415904,0xf253b5904,0xf253b5104,0x52544a5d3a425007,0x544a3a5d04,0x4a541703,0x544a163a04,0x52544a401c3b222e5009,0x4a5402,0x554a3a40506f06,0x4a01,0x5301,0x3a6c4003,0x164102,0x3a1602,0x1701]
private def clauseWords5 : Array Nat := #[0x0]
private def clauseWords (i : Nat) : Nat :=
  let k := i/24
  (if k < 3 then (if k < 1 then clauseWords0 else (if k < 2 then clauseWords1 else clauseWords2)) else (if k < 4 then clauseWords3 else (if k < 5 then clauseWords4 else clauseWords5)))[i%24]?.getD 0

private def steps0 : Array Nat := #[0x2000e3148fe5585309bc059c4ba2207a03b474ada4dba01fda9420b15e5a0a6bd0e12,0x6003cee3d022a3dc9428da118201fd231bf10984de02b525065d05372431b5f50329c2e691eb5010a61d0cfbcbd0e19,0x200103c9352af2c65bc1af414dc10ca48d40cc92f0ac5294560ebf33b1149c2de87424113,0x5684780bb175790bd0e06,0xc00035e50338e182b13f337c17622863447478853a495e873321c5204162bcb2b4d12,0x170012cd18df2c7035e829a9c2d40ce48608c100fe918ea254c26f016fc46f5064a6b50618ecc237a1ca8bf71d6d1719,0x16000ac42c75f99dd8a4e160171790bd0ead08f01450ba37b0d,0x200010f01589385bf33bb14e074929579674b305378b7c83ba882f439ba8f05411,0x1401ca0a70b7e677a29728cb1de494818c43c3d0e0b,0x1002dc44f254c26f0168988f46807ec50ecca1d610ac49c2df99d88a5ca32c75e87724a13,0xb800966963b4cdf0c7545508c100fedc44e254c26f015b18835e829a9c2f3c32819a05ef43aa91f24a16,0x80100fedc44f254c26f014eb08d31126ca0670c7305534ce1589385bf33b114b94658ebd0ee49485ffa36754118,0x70000b8035e829a9c2f343724a503324bde8729230b,0x220004e045babcb30555ca3cd4e0a6bd0e68b3c92bb1d77170d]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x5,0x5,0x16,0x26,0x36,0x35,0x45,0x45,0x56,0x55,0x55,0x66,0x75,0x75,0x86,0x96,0x96,0x96,0x96,0x1,0x1,0x1,0x1]
private def witnesses1 : Array Nat := #[0x1,0x1,0x1,0x202,0x13,0x622,0x623,0x803,0x833,0xe83,0x93,0xa93,0xe93,0x1282,0x207,0x207,0x207,0x207,0x207,0x207,0x807,0x807,0x807,0x807]
private def witnesses2 : Array Nat := #[0x807,0x807,0x807,0xc07,0x1007,0x417,0x627,0x837,0x837,0x837,0xc57,0xe67,0x5a,0xea,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x417,0x207,0x207]
private def witnesses3 : Array Nat := #[0x207,0x807,0x807,0x807,0x807,0x207,0x207,0x807,0x807,0x207,0x207,0x207,0x207,0x207,0x22190a63a1208,0x10731483104098,0x41010a63a1238,0xe629062081288,0x12731483104088,0x204a0e6290628,0xe62900110d288,0x41010a63a1238,0x41010a63a1238,0x2020d28398a28]
private def witnesses4 : Array Nat := #[0x43200a63a1218,0x831040941cc58,0xa41882041d268,0x849cc520c418,0x4298e848c418,0x800886941cc58,0x941cc520c418,0x941cc520c418,0x2020d09398a28,0x807,0x807]
private def witnesses (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then witnesses0 else witnesses1) else (if k < 3 then witnesses2 else (if k < 4 then witnesses3 else witnesses4)))[i%24]?.getD 0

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
  let word := steps (i-107)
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

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 1) ⟨decode,db i⟩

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
private theorem checkGeometryBlock2 : Masks.RangeTrue checkGeometry 64 96 :=
  Masks.of_slice (test := checkGeometry) (first := 64) (count := 32) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock3 : Masks.RangeTrue checkGeometry 96 107 :=
  Masks.of_slice (test := checkGeometry) (first := 96) (count := 11) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 107 121 :=
  Masks.of_slice (test := checkLogic) (first := 107) (count := 14) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 10 decode choices 1 :=
  EndpointCases.branch_from_blocks decode choices 1 db hint why 107 120 (by decide +kernel)
    (Masks.join (Masks.join checkGeometryBlock0 checkGeometryBlock1) (Masks.join checkGeometryBlock2 checkGeometryBlock3))
    checkLogicBlock0

end W9061608.GraphResolution.Cases10.B4

