import GraphAudit

namespace W9061608.GraphResolution.BitPath7

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x202c3824905,0x202c3a4ac05,0x202c124ac05,0x201c124ac05,0x161c124ac05,0x425c2ba04,0x22302a5ae05,0xcaf02,0x8c5bc03,0x8ccbc03,0x2424126b005,0x4c2be03,0x942be03,0x382a7b204,0x28243a8b405,0xa47c203,0xa49c203,0x1c305a9b605,0x74bc403,0x28488905505,0x28488aab805,0x284882ab805,0x284482ab805,0x244482ab805]
private def clauseWords1 : Array Nat := #[0x528d0c604,0xd58ad03,0xdd8ad03,0xe58ad03,0xdd9ad03,0xe59ad03,0xe5aad03,0xdd9af03,0xe59af03,0xe5aaf03,0xe5ab103,0x17ad02,0x1ead02,0xfd68503,0x1faf02,0x10d68f03,0xe56a103,0x11d6a103,0xedca103,0x10dca903,0x22b902,0x28b02,0x79302,0x5cc8503]
private def clauseWords2 : Array Nat := #[0x10a502,0x152a303,0x8518503,0x78b02,0x79902,0x3d4a303,0x109902,0xba302,0x78502,0x5ce8503,0x5d28503,0x108f02,0x5d48f03,0x8549703,0x59302,0xc9d02,0xca502,0x99d02,0x12a902,0x129d02,0x129302,0xea902,0x4801,0x5401]
private def clauseWords3 : Array Nat := #[0x250502,0x270f02,0x281702,0x292102,0x272502,0x262302,0x252102,0x1482a303,0x262102,0x282102,0x272102,0x1287a503,0x128ba503,0x138ba903,0x1487a303,0x1382a303,0x9c14ca904,0x1402a303,0x130ba903,0x2c8110e04,0x80b2203,0x13c553305969c07,0x232c8268f05,0x101602]
private def clauseWords4 : Array Nat := #[0x4088b8504,0x17448022905,0x8025124a1c8e07,0x2001,0x3889c8a04,0x1701,0x110402,0x2979c03,0x2201,0x0]
private def clauseWords (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then clauseWords0 else clauseWords1) else (if k < 3 then clauseWords2 else (if k < 4 then clauseWords3 else clauseWords4)))[i%24]?.getD 0

private def steps0 : Array Nat := #[0x1a01f9db138318912968b46bc9a83accbb88f506254afc00402b234810,0x29800d2da19662d1af26923d41ea53c304b23487016d8e0d,0xe001ac88b603,0xd802ae1aa98f505305c4e1a5ba724ce662eb52686412c8d21c050f,0xf001cd2cd0164d2bf2ae18a58f522a9ba72bce5a2e7d2001049948f40ac8d22f0f9b32e2215,0x1a01c9d40ccbb80cb97995a2e44aab389a88f51d250c,0x500b530db106b1e0f8d20813570cbb88f521250b,0x3c0073406b234804,0x400032e8066a4a1aca19d993998bc43a550884c9a42ce23d4c2a70056e8ef9612,0x10000cb9b199d286b2a53b1a007,0x44007349541d8f14c284c0a1553b7c4f20a247564528e18258f51ba37aa71a012,0x3400530a131f130c2a74a46bc8b69749b198a74a2860963d450e422cca5e348763f1a014,0x3e008b6974b2970e646b2a53b1a008,0x108028e18258f50734a341d8f164d33f8aa739c0cb9b199d2b1a05a2f30411,0x3200530a1318251cd28d030a54c7824ee9ca539b19974840b48f422cca5dd8f8d21905c68342216]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x6,0x6,0x6,0x6,0x5,0x16,0x15,0x15,0x15,0x26,0x25,0x25,0x36,0x46,0x45,0x45,0x56,0x55,0x66,0x66,0x66,0x66,0x66]
private def witnesses1 : Array Nat := #[0x65,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x202,0x203,0x403,0x413,0x803,0xc02,0xc03,0x63,0x863,0xa63,0x207,0x207,0x407]
private def witnesses2 : Array Nat := #[0x207,0x207,0x407,0x207,0x207,0x207,0x207,0x207,0x407,0x407,0x407,0x807,0x807,0xa07,0x417,0x417,0x417,0x627,0x627,0x627,0x827,0x837,0x443214c08,0x1483104068]
private def witnesses3 : Array Nat := #[0x43214c18,0x820214c38,0xc41014c48,0x1062080c58,0x10a6104038,0xc85304028,0xc520c418,0x1062004c58,0x406290628,0xc41018a48,0x820314838,0x83118a18,0xa4188c18,0x820290c38,0x182020c458,0x801314838,0x801290c38,0xc40098a48,0x405310628]
private def witnesses (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then witnesses0 else witnesses1) else (if k < 3 then witnesses2 else witnesses3))[i%24]?.getD 0

private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauseWords i
  (unpack 7 (c%256) (c>>>8)).map literal

private def decodeStep (raw : Nat) : Masks.Step :=
  let row := raw >>> 7
  let pivot := raw % 128
  if pivot = 0 then .clash row else if pivot%2 = 0 then .positive row (pivot/2) else .negative row (pivot/2)

private def hint (i : Nat) : List Masks.Step :=
  let word := steps (i-91)
  (unpack 14 (word%256) (word>>>8)).map decodeStep

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.edge 0 3,.edge 1 3,.edge 2 3,.edge 0 4,.edge 1 4,.edge 2 4,.edge 3 4,.edge 0 5,.edge 1 5,.edge 2 5,.edge 3 5,.edge 4 5,.edge 0 6,.edge 1 6,.edge 2 6,.edge 3 6,.edge 4 6,.edge 5 6,.two 0,.two 1,.two 2,.two 3,.two 4,.two 5,.two 6,.high 0,.high 1,.high 2,.high 3,.high 4,.high 5,.high 6,.covered 0,.covered 1,.covered 2,.covered 3,.covered 4,.covered 5,.covered 6]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def why (i : Nat) : Reason 7 :=
  let raw := witnesses i
  let u : Fin 7 := ⟨(raw/16%32)%7,Nat.mod_lt _ (by decide)⟩
  let v : Fin 7 := ⟨(raw/512%32)%7,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | 8 => .expose u (unpack 5 6 (raw/512))
  | _ => .outside u (unpack 5 6 (raw/512))

private def checkGeometry (i : Nat) : Bool := (why i).check ⟨decode,db i⟩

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
private theorem checkGeometryBlock2 : Masks.RangeTrue checkGeometry 64 91 :=
  Masks.of_slice (test := checkGeometry) (first := 64) (count := 27) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 91 106 :=
  Masks.of_slice (test := checkLogic) (first := 91) (count := 15) (by decide +kernel)

theorem graph_obstruction : LongestObstruction 7 :=
  Masks.graph_obstruction decode db hint why 91 105 (by decide +kernel)
    (Masks.join checkGeometryBlock0 (Masks.join checkGeometryBlock1 checkGeometryBlock2))
    checkLogicBlock0

end W9061608.GraphResolution.BitPath7

