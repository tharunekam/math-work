import Model10

namespace W9061608.GraphResolution.Cases10.B5

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x4a3a200e04855c07,0x4b21177004,0x4b3b177004,0x4c2e22180a875e07,0x3e30241204896007,0x5040321c0a8b6207,0x524228120e8d6407,0x296502,0x53297803,0x53437803,0x19177a03,0x1d177a03,0x55177a03,0x4628242220916807,0x583632302e936a07,0x592f7e03,0x59317e03,0x59337e03,0x4642403e3a956c07,0x585452504c4a9707,0x585452504c976e07,0x585452504a976e07,0x5854524c4a976e07,0x5854504c4a976e07]
private def clauseWords1 : Array Nat := #[0x5852504c4a976e07,0x5452504c4a976e07,0x534b6f03,0x615f5d03,0x6f5f5d03,0x6f615d03,0x6d635d03,0x6f655d03,0x6d695d03,0x6f695d03,0x6d6b5d03,0x69615f03,0x6f695f03,0x6f6d5f03,0x6b636103,0x6b656303,0x6f656303,0x6b696303,0x6d6b6303,0x6f696503,0x5f5d02,0x656302,0x796302,0x7b5d1703]
private def clauseWords2 : Array Nat := #[0x7b6502,0x7b6902,0x6d6b02,0x7f6d02,0x716f4b03,0x796f5303,0x7b6f5503,0x7f6f5903,0x6f6d02,0x3b3f02,0x211902,0x172302,0x17554d03,0x212f02,0x3b2f02,0x3b4d02,0x3b431703,0x4b531703,0x3b471703,0x4b552103,0x3b551703,0x3b2102,0x4b593b03,0x4d5102]
private def clauseWords3 : Array Nat := #[0x2f3f02,0x4d3f02,0x4d2f02,0x252902,0x3f5102,0x3f2502,0x515502,0x334302,0x33595303,0x514302,0x415302,0x513302,0x434702,0x433702,0x432902,0x53592903,0x53594303,0x374702,0x555902,0x554702,0x475902,0x501,0xf01,0x1601]
private def clauseWords4 : Array Nat := #[0xb3b02,0xb3f02,0xb4d02,0x133b02,0x134d02,0x135102,0x174102,0x194302,0x195102,0x1d4d02,0x214302,0x215102,0x235302,0x255502,0x293b02,0x294d02,0x2f4702,0x374d02,0x3f5902,0x474d02,0x4d5902,0xb174303,0xb175103,0xb215303]
private def clauseWords5 : Array Nat := #[0xb255303,0xb474b03,0xb4b5903,0x13174303,0x13474b03,0x134b5903,0x17253b03,0x17254303,0x17293f03,0x172f5103,0x17314b03,0x17315303,0x17334703,0x17334d03,0x17375103,0x17475103,0x17515903,0x193f4b03,0x1d434b03,0x1d474b03,0x1d4b5903,0x213f5303,0x21475303,0x21535503]
private def clauseWords6 : Array Nat := #[0x21535903,0x29474b03,0x294b5503,0x294b5903,0x2f434b03,0x3b4b5103,0x434b5903,0x8401,0x9601,0x8c1702,0x944b02,0x945902,0x8c5102,0x864b02,0x8a4b02,0x92174303,0x94175303,0x94175903,0x8c175903,0x90175503,0x8c174d03,0x88175103,0x8a175303,0x904b02]
private def clauseWords7 : Array Nat := #[0x924b02,0x903b5903,0x86175303,0x90175303,0x90175103,0x90174d03,0x88174d03,0x90174b03,0x8617435904,0x8817435904,0x861729315105,0x8a17214d04,0xb17475304,0x88175303,0x92175303,0x524a3a4c5105,0x524c3a4a505406,0x4a523a4c04,0x4a3a6f52124628912009,0x4a523a03,0x52544a3b65182e4c0a500a,0x4a5202,0x539130874a3b06,0x6828209142953a6c4609]
private def clauseWords8 : Array Nat := #[0x5318874c5e4706,0x5d5320913a95466f08,0x874c4a3a9591538b50200a,0x918b533a95874a4c5009,0x9593304a3a5106,0x4a01,0x4d01,0x585020464305,0x58506c3a206f4607,0x3a2050586f05,0x205502,0x3a2050545805,0x3a505903,0x3a58502004,0x3a5002,0x5101,0x0]
private def clauseWords (i : Nat) : Nat :=
  let k := i/24
  (if k < 4 then (if k < 2 then (if k < 1 then clauseWords0 else clauseWords1) else (if k < 3 then clauseWords2 else clauseWords3)) else (if k < 6 then (if k < 5 then clauseWords4 else clauseWords5) else (if k < 7 then clauseWords6 else (if k < 8 then clauseWords7 else clauseWords8))))[i%24]?.getD 0

private def steps0 : Array Nat := #[0x4004c3f1d61a588b2310387812f3b236819760b1c5f4b250628651351439c8c1f65166e98964e5588595f16005c97845e0f5d056b211b,0x1b00005c97845e0f6a21035e0f2f3b236719750bb08604607b13b1881031377f5d057f2512425c47386d196e66415f16723f9b94135898961c,0x18009896366f0c7a5f165a59b854b75108,0x7f0006421f65998c0d243b235f162169005c97845e0f5d050c,0x28000664998c5e0f6a430562620b66418533691db38aba20156e98963c5547517459641373476f29ad905f16b94c17,0xd0042470729a99013583b232b69196e989645217e255f160c,0x2b00166e989688590d6842477e253b234521ac90bc504455600b3e2f3f4d0a19307b06646313998c6e295e0f40435f16bb3a19,0x3003e2f3f4d600b235f0460393f63135d05b5880a19317b0d6842476e297e255f1645216c2313,0x4d00123e66410d243b235f1606,0x300702fb40b5f166c2305,0x900bf42216908293579386d06,0x78000d2457296c232069050a50330b1d1e63126c723f52415843175898960c55c16fc0470a192f7b5f162c5f005c97845e0f5d051a,0x2500176e98968f559059126c8e478d3f52416a43035e3a193d2f6c23770bc22010,0x2200005c97845e0f5d056b21126c87474c3f664151430e6a812f863788595f16533311,0x12007347493f2a6d0e6a4a2f7137745909432e79056285336641620b691dc34ca68ac451a094b692be3bab908331aa865f16bd521a,0x7f0006424153a48c6f295e0f2d650424493f6413ae885d0526610e6a4a2f71377459a89282310562853366415f16620b47519e8ac54a691d1c,0x290005626641750b9e8a8a1d0e6a942f55379f9282314f330d6856293b23af90c54a7f255f1613,0x24000d688029a7904d25035e8919482fc64d9d863b23610b123ec7439a94c54a66415f1612,0x270005626641790b9e8a8b1d0e6a702f8433a8928231593706641a539129998c5f1654435e0f7c13c54ac846386d17,0xd0031690c7a9229c54a3b23a3905f165b476d250a,0x41005f16c54a14529896c64dc96f07,0x5008c1d7a0b9e8a2d63066441539329a28c5e0f7d131133337f126c66419643c54aa1945f165c47723f15,0xcb00ca5502,0x34000170146e9896c64d4355cd20cc5941535f16c54a0b]
private def steps1 : Array Nat := #[0x3200126c664151439a94953b87474c3f0e6a812f53338859a8928231c54a86375f1611,0x14009896c64d445541534659346f0270c54a5f16ce3acf510c]
private def steps (i : Nat) : Nat :=
  let k := i/24
  (if k < 1 then steps0 else steps1)[i%24]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x5,0x5,0x16,0x26,0x36,0x46,0x45,0x45,0x45,0x55,0x55,0x55,0x66,0x76,0x75,0x75,0x75,0x86,0x96,0x96,0x96,0x96,0x96]
private def witnesses1 : Array Nat := #[0x96,0x96,0x95,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x202,0x832,0x833,0xa03]
private def witnesses2 : Array Nat := #[0xa43,0xa63,0x1072,0xe83,0x93,0x893,0xa93,0xe93,0x1282,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0xa07,0xa07,0xa07,0xc07,0xa07,0xc07,0x1007,0x417]
private def witnesses3 : Array Nat := #[0x417,0x417,0xe17,0x627,0x627,0xc27,0x837,0x837,0x837,0x837,0x837,0xe37,0xa47,0xa47,0xc47,0xc47,0x1047,0xc57,0xc57,0xc57,0xe67,0x5a,0xfa,0x16a]
private def witnesses4 : Array Nat := #[0x207,0x417,0x617,0x207,0x417,0x627,0x207,0x417,0x417,0x417,0x207,0x207,0x417,0x627,0x207,0x417,0x417,0x417,0x627,0x417,0x417,0x207,0x207,0x207]
private def witnesses5 : Array Nat := #[0x417,0x207,0x207,0x207,0x207,0x207,0xa07,0x207,0x207,0x207,0xa07,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207]
private def witnesses6 : Array Nat := #[0x207,0x207,0x207,0x207,0x207,0x1007,0x207,0x22190a63a1208,0x10731483104098,0x62080a63a1248,0xe629062081288,0x12731483104088,0xa63a123104048,0x941cc520c418,0x4102507314838,0xc500443221278,0xe628022191288,0x1273140110c888,0x62080a63a1248,0xe84940110c868,0x62080a63a1248,0x202906941cc28,0x410148941cc38,0xa4188204a0e68]
private def witnesses7 : Array Nat := #[0xc520c41025078,0xa41882041d268,0x531d0920c418,0xa0088644a0e68,0xe848c41014868,0xe84840520c468,0x642802941cc28,0xa4188204a0e68,0x531d2820c418,0x20298e9410628,0x5218e21a5018,0x414a0e6014838,0x207,0x20298e8490628,0xc500443225078]
private def witnesses (i : Nat) : Nat :=
  let k := i/24
  (if k < 4 then (if k < 2 then (if k < 1 then witnesses0 else witnesses1) else (if k < 3 then witnesses2 else witnesses3)) else (if k < 6 then (if k < 5 then witnesses4 else witnesses5) else (if k < 7 then witnesses6 else witnesses7)))[i%24]?.getD 0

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
  let word := steps (i-183)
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

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 2) ⟨decode,db i⟩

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
private theorem checkGeometryBlock5 : Masks.RangeTrue checkGeometry 160 183 :=
  Masks.of_slice (test := checkGeometry) (first := 160) (count := 23) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 183 209 :=
  Masks.of_slice (test := checkLogic) (first := 183) (count := 26) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 10 decode choices 2 :=
  EndpointCases.branch_from_blocks decode choices 2 db hint why 183 208 (by decide +kernel)
    (Masks.join (Masks.join checkGeometryBlock0 (Masks.join checkGeometryBlock1 checkGeometryBlock2)) (Masks.join checkGeometryBlock3 (Masks.join checkGeometryBlock4 checkGeometryBlock5)))
    checkLogicBlock0

end W9061608.GraphResolution.Cases10.B5

