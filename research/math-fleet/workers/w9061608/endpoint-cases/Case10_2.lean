import Model10

namespace W9061608.GraphResolution.Cases10.B2

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x4a3a20160e855c07,0xf055d03,0x3b055d03,0x2117057004,0x4b17057004,0x4c2e22180a875e07,0xb5f02,0x4d197203,0x4d237203,0x13057403,0x25057403,0x31057403,0x3f057403,0x5040321c0a8b6207,0x524228120e8d6407,0x53297803,0x54361c18168f6607,0x196702,0x55177a03,0x55197a03,0x4628242220916807,0x583632302e936a07,0x59337e03,0x59377e03]
private def clauseWords1 : Array Nat := #[0x4642403e3a956c07,0x585452504c4a9707,0x585452504a976e07,0x5854504c4a976e07,0x5852504c4a976e07,0x5452504c4a976e07,0x55534b8204,0x6f655d03,0x69675d03,0x6f675d03,0x6d695d03,0x6f695d03,0x6d635f03,0x6f635f03,0x6d675f03,0x6f6b5f03,0x6d6b6303,0x5f5d02,0x735d02,0x715f02,0x755d0503,0x755f02,0x756302,0x656302]
private def clauseWords2 : Array Nat := #[0x7b711703,0x676502,0x7b7902,0x696702,0x7b6902,0x6b6902,0x7f6d02,0x796f5303,0x7b6f5503,0x7f6f5903,0x6f6d02,0x836d02,0x50b02,0x17190503,0x21230503,0x4b4d0503,0x172302,0x3b4d02,0xf0502,0x171d0503,0x4b510503,0x4b3f0503,0x4b552103,0x3b2102]
private def clauseWords3 : Array Nat := #[0x4d5102,0x4d3f02,0x314102,0x1d2902,0x515502,0x415302,0x434702,0x53552903,0x435502,0x432902,0x555902,0x554702,0x553702,0x475902,0x401,0x52f02,0x53b02,0xf4d02,0x174102,0x194302,0x195102,0x1d4d02,0x214302,0x215102]
private def clauseWords4 : Array Nat := #[0x235302,0x255502,0x294d02,0x2f5502,0x374d02,0x3b5502,0x3f5902,0x474d02,0x4d5902,0x5134b03,0x5174303,0x5174d03,0x5175103,0x5194103,0x5194b03,0x51d4b03,0x5215303,0x5234303,0x5235103,0x5294b03,0x5374b03,0x5474b03,0x54b5903,0x17334703]
private def clauseWords5 : Array Nat := #[0x19475303,0x19535903,0x21315503,0x21414d03,0x21415903,0x21535903,0x23414b03,0x23435903,0x25434b03,0x334b5503,0x3f535503,0x414d5503,0x8401,0x9601,0x860502,0x944b02,0x945902,0x905502,0x8e052303,0x94054d03,0x94055903,0x86055903,0x86055503,0x8e055303]
private def clauseWords6 : Array Nat := #[0x86055103,0x8c4b02,0x94175303,0x8e4b02,0x8a175303,0x904b02,0x924b02,0x944b5303,0x8c415903,0x92215503,0x94535503,0x8a054d03,0x8a054b03,0x523415504,0x9405235504,0x5334d5504,0x521335504,0x8e054d03,0x90054d03,0x92054d03,0x9005195304,0x59466c3e951906,0x124a5d4c5e3e165250540a,0x6f4c585536185d07]
private def clauseWords7 : Array Nat := #[0x58364a42554c46166f09,0x36504258554a2491464c160b,0x36425550584a4624914c0a,0x4a5502,0x4d463e9558504a1c365416210c,0x4a544d03,0x4c544a16585006,0x4c4a165104,0x4a503e16544c595d08,0x4c544a1604,0x3e425f4c544a501c4017590b,0x4a01,0x1701,0x684302,0x6701,0x5301,0x0]
private def clauseWords (i : Nat) : Nat :=
  let k := i/24
  (if k < 4 then (if k < 2 then (if k < 1 then clauseWords0 else clauseWords1) else (if k < 3 then clauseWords2 else clauseWords3)) else (if k < 6 then (if k < 5 then clauseWords4 else clauseWords5) else (if k < 7 then clauseWords6 else clauseWords7)))[i%24]?.getD 0

private def steps0 : Array Nat := #[0x5800183a5b436d41560405,0xe001f65010f988c1840023b7f434b29101c1737397f21678a8e0522572f86863c0ba51955473a6d1d6e8c9456041958859619,0x180053473a6d0c3f2c755043653b9e949d410522632f8e86295f3c0b56040f,0x2700055e8e863c0b3e23156a7a31a033632f99920020653b8484420f5604a75d1319387b12,0x2200005c8484420f14684f29602370215604186c823f4d41653b9a941c528596a86f11,0x1400346940230321560430710f291c528596386f3279127aa9160d,0xb002e751530a392632f286b186c493f653b8b940d6283415d1d9f333c0b9b8a5604aa4c543750434c51899053476125525919,0x3a00186c7b415e43473b1a6e85967053560409,0x20001066a18e07191468a2900a252c75622908232a73005c413b8484590fac216747493f8b94685948515d1d64376b17560419,0x1400784723690f2937791b6e0a252c75a49005183c0b572f86866023295f005c583b8484420f702156041952859617,0x2900055e3c0b572f908672235c19005c583b8484420f56045f210d,0x5003c0b572f8d8660237919a652295f09132c7556040b,0x3a001d6e85967d53186c55475e438c947c410020583b8484420f5604b05d663fae58af5112,0x94001d5285963a6f0d8b1633367f060b2463186c55478894583b56040e,0x770018469294583b3a6d0d32948a195225631b6e8596b2595a416a436c51431d0c3f2d75055e3c0b572f86863d1956044023b116ad4dab551c,0x2b000470b34a055e3c0b572f86863d196b4d560440230b,0x140095905e218025b34a7123560451294e4709,0x2600186c8794453f7547583b4d41055e3c0b572f868611193f4d60230e52918c316573296913b34a420f5604b543336918,0x3b001e82186c97944d41453f7547583b504310548f8e7437b4176e196f1d5604b34ab66712,0x3500156a96927659572f4a31146895906125462175477e230d40445181339c8a3c0b2f630e64918cb75373296913420f50431054938e7437b4176e196f1d5604b34ab66722]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x5,0x5,0x5,0x5,0x16,0x15,0x15,0x15,0x25,0x25,0x25,0x25,0x36,0x46,0x45,0x56,0x55,0x55,0x55,0x66,0x76,0x75,0x75]
private def witnesses1 : Array Nat := #[0x86,0x96,0x96,0x96,0x96,0x96,0x95,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x202,0x203,0x13,0x403,0x413,0x433,0x832]
private def witnesses2 : Array Nat := #[0xa04,0xa42,0xa44,0xc52,0xa63,0xe62,0xe83,0x893,0xa93,0xe93,0x1282,0x1283,0x207,0x407,0x407,0x407,0x207,0x207,0x407,0x407,0x407,0x407,0xc07,0xc07]
private def witnesses3 : Array Nat := #[0x417,0x417,0x627,0x837,0x837,0x837,0xa47,0xc47,0xa47,0xc47,0xc57,0xc57,0xe57,0xe67,0x4a,0x207,0x407,0x207,0x207,0x417,0x417,0x417,0x207,0x207]
private def witnesses4 : Array Nat := #[0x417,0x627,0x417,0x417,0x417,0x207,0x627,0x417,0x417,0x407,0x407,0x407,0x407,0x207,0x407,0x407,0x407,0x207,0x207,0x407,0x407,0x407,0x407,0x207]
private def witnesses5 : Array Nat := #[0x417,0x417,0x207,0x207,0x207,0x207,0x207,0x417,0x207,0x207,0x627,0x417,0x22190a63a1208,0x10731483104098,0x2190a63a1218,0xe629062081288,0x12731483104088,0xe849483104068,0x83100263a1258,0xe629062005288,0x12731483100288,0x2190a63a1218,0x2190a63a1218,0xc742483100258]
private def witnesses6 : Array Nat := #[0x2190a63a1218,0x6208128398a48,0xe628022191288,0x831040941cc58,0x410148941cc38,0xa4188204a0e68,0xc520c41025078,0xe629062081288,0xa63a503104048,0xc0088642a5078,0xe62a483104088,0x400a507314838,0x4102507314838,0x207,0xe608043215288,0x207,0x407,0x831002941cc58,0xa4188014a0e68,0xc520c400a5078,0xa1008644a0e68]
private def witnesses (i : Nat) : Nat :=
  let k := i/24
  (if k < 3 then (if k < 1 then witnesses0 else (if k < 2 then witnesses1 else witnesses2)) else (if k < 5 then (if k < 4 then witnesses3 else witnesses4) else (if k < 6 then witnesses5 else witnesses6)))[i%24]?.getD 0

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
  let word := steps (i-165)
  (unpack 16 (word%256) (word>>>8)).map decodeStep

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

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 0) ⟨decode,db i⟩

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
private theorem checkGeometryBlock3 : Masks.RangeTrue checkGeometry 96 128 :=
  Masks.of_slice (test := checkGeometry) (first := 96) (count := 32) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock4 : Masks.RangeTrue checkGeometry 128 160 :=
  Masks.of_slice (test := checkGeometry) (first := 128) (count := 32) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkGeometryBlock5 : Masks.RangeTrue checkGeometry 160 165 :=
  Masks.of_slice (test := checkGeometry) (first := 160) (count := 5) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 165 185 :=
  Masks.of_slice (test := checkLogic) (first := 165) (count := 20) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 10 decode choices 0 :=
  EndpointCases.branch_from_blocks decode choices 0 db hint why 165 184 (by decide +kernel)
    (Masks.join (Masks.join checkGeometryBlock0 (Masks.join checkGeometryBlock1 checkGeometryBlock2)) (Masks.join checkGeometryBlock3 (Masks.join checkGeometryBlock4 checkGeometryBlock5)))
    checkLogicBlock0

end W9061608.GraphResolution.Cases10.B2

