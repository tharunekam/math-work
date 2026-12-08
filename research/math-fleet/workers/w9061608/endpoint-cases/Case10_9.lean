import Model10

namespace W9061608.GraphResolution.Cases10.B9

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x3a20160e04855c07,0x4c2e22180a875e07,0x4d197203,0x4d237203,0x3e30241204896007,0x5040321c0a8b6207,0x524228120e8d6407,0x53137803,0x54361c18168f6607,0x4628242220916807,0x583632302e936a07,0x4642403e3a956c07,0x585452504c976e07,0x534d4b8204,0x554d4b8204,0x59514b8204,0x55534b8204,0x6b615d03,0x67635d03,0x69635d03,0x67655d03,0x6d655d03,0x69675d03,0x6b695d03]
private def clauseWords1 : Array Nat := #[0x6d695d03,0x5f5d02,0x735d02,0x796302,0x6f5d4b03,0x835d4b03,0x4b510b03,0x191d02,0x2f3302,0x192502,0x233102,0x190b02,0x131d02,0x314102,0x3f5102,0x333702,0x415302,0x513302,0x293702,0x435502,0x555902,0x554702,0x553702,0x475902]
private def clauseWords2 : Array Nat := #[0x501,0xf01,0x1701,0x2101,0x3b01,0x4a01,0x134d02,0x135102,0x195102,0x1d4d02,0x235302,0x255502,0x294d02,0x2f4702,0x2f5502,0x374d02,0x3f5902,0x474d02,0xb1d4b03,0xb254b03,0xb294b03,0xb374b03,0xb474b03,0x13235503]
private def clauseWords3 : Array Nat := #[0x13334b03,0x134b5903,0x19294b03,0x19335303,0x19415903,0x19475303,0x1d2f5303,0x1d374b03,0x1d4b5903,0x23375103,0x23414b03,0x25375303,0x25434b03,0x254b5103,0x294b5503,0x294b5903,0x2f4b5103,0x314b5303,0x334b5503,0x374b5903,0x3f4b5503,0x434b5903,0x8401,0x9601]
private def clauseWords4 : Array Nat := #[0x944b02,0x905502,0x8e5302,0x864b02,0x8c4b02,0x8a4b02,0x8e4b02,0x904b02,0x924b02,0x884b5103,0x8a4b5303,0x8c4b5503,0x944b5503,0x524c505404,0x58362e324628244108,0x525502,0x4c5102,0x504c5203,0x5346225436180b07,0x4654364c225350304012180b,0x53405022461906,0x4c225030405354364609,0x534c224704,0x4c01]
private def clauseWords5 : Array Nat := #[0x0]
private def clauseWords (i : Nat) : Nat :=
  let k := i/24
  (if k < 3 then (if k < 1 then clauseWords0 else (if k < 2 then clauseWords1 else clauseWords2)) else (if k < 4 then clauseWords3 else (if k < 5 then clauseWords4 else clauseWords5)))[i%24]?.getD 0

private def steps0 : Array Nat := #[0x1300040c5b37a03b9a38a338b405e8f00ff04a156d0cc9750eb94e48c92263162fcb1c6f6a940171a1db321642ec43d802de841b,0x5c0002e343b642ec43d802de8414d494c74490968a446cc873c8354a0f,0x11c003096b8c2aca248b0c8186900b8cc8590bb10f600b7a105b62b43b87fb251a1dee4158b2b8ddf17da335a8f58a5aa53b251b,0x44005350f593b0744df449293308c098ff4c43713aa4a88c4091582f3c16e0671c3354a32be0171a1db321642ec43d802de841b,0x36806f5502,0x2c000171a1db10f600b7a104b46790864acc862148866c51cc85e10eb54a10,0x48002b16a8a4066219b1474e1d025d8e19aa5720b32be0171a1db321642ec43d802de8413,0x980005c6876c85d887b005bd081588f8ea30bd5152ccc4b46790424acc86514b54a12,0x280241de417aa2a419b54a36c61de398974190a,0xc80005c6876cc8590bb10f600b7a100af63868c16d52a68cbd2f0e,0x4c002b14f1d8a179629399896854539e42992f536b262a10482a9d836a940171a1db321642ec43d802de84ec8ee88f8a970511b,0x540012499e40191c1472cd219086a9bc296c279230a328866043269cdf9bb91dcd1c3957ba61d836a940171a1db321642ec43d802de841d]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x16,0x15,0x15,0x26,0x36,0x46,0x45,0x56,0x66,0x76,0x86,0x96,0x95,0x95,0x95,0x95,0x1,0x1,0x1,0x1,0x1,0x1,0x1]
private def witnesses1 : Array Nat := #[0x1,0x202,0x203,0x833,0x1202,0x1203,0x207,0x417,0x417,0x417,0x417,0x617,0x627,0x627,0x627,0x837,0x837,0xe37,0xa47,0xa47,0xc57,0xc57,0xe57,0xe67]
private def witnesses2 : Array Nat := #[0x5a,0xfa,0x17a,0x21a,0x3ba,0x4aa,0x417,0x627,0x417,0x417,0x417,0x627,0x417,0x417,0x417,0x417,0x627,0x417,0x207,0x207,0x207,0x207,0x207,0x417]
private def witnesses3 : Array Nat := #[0x207,0x207,0x207,0x417,0x417,0x417,0x417,0x207,0x207,0x417,0x207,0x627,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x207,0x22190a63a1208,0x10731483104098]
private def witnesses4 : Array Nat := #[0xe629062081288,0xe849483104068,0xc742483104058,0x941cc520c418,0x6208128398a48,0x4102507314838,0x831040941cc58,0xa4188204a0e68,0xc520c41025078,0x2048c8531d028,0x410248531d038,0x620812531d048,0xe629062081288]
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
  let word := steps (i-109)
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

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 5) ⟨decode,db i⟩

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
private theorem checkGeometryBlock3 : Masks.RangeTrue checkGeometry 96 109 :=
  Masks.of_slice (test := checkGeometry) (first := 96) (count := 13) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 109 121 :=
  Masks.of_slice (test := checkLogic) (first := 109) (count := 12) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 10 decode choices 5 :=
  EndpointCases.branch_from_blocks decode choices 5 db hint why 109 120 (by decide +kernel)
    (Masks.join (Masks.join checkGeometryBlock0 checkGeometryBlock1) (Masks.join checkGeometryBlock2 checkGeometryBlock3))
    checkLogicBlock0

end W9061608.GraphResolution.Cases10.B9

