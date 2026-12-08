import Model10

namespace W9061608.GraphResolution.Cases10.B6

open W9061608.GraphResolution.ExtendedGeometry

private def clauseWords0 : Array Nat := #[0x4a3a160e04855c07,0x4c2e22180a875e07,0x3e30241204896007,0x5040321c0a8b6207,0x524228120e8d6407,0x54361c18168f6607,0x23217c03,0x29217c03,0x47217c03,0x583632302e936a07,0x4642403e3a956c07,0x585452504c4a9707,0x585452504c976e07,0x585452504a976e07,0x5854504c4a976e07,0x5852504c4a976e07,0x5452504c4a976e07,0x594b6f03,0x534d6f03,0x6f5f5d03,0x65615d03,0x67635d03,0x6f675d03,0x6f6b5d03]
private def clauseWords1 : Array Nat := #[0x6f6d5d03,0x6f6b6103,0x5f5d02,0x615f02,0x7d5d2103,0x6f6d02,0x212502,0x211902,0x212f02,0x4b552103,0x3b2102,0x4b592103,0x4b472103,0x4d3f02,0x314102,0x415302,0x331d02,0x555902,0x501,0xf01,0x1701,0x2001,0xb3f02,0x134d02]
private def clauseWords2 : Array Nat := #[0x1d4d02,0x213702,0x214302,0x215102,0x235302,0x3f5902,0x4d5902,0xb215303,0x13214103,0x13215303,0x21315503,0x21334b03,0x213f4b03,0x213f5303,0x21415503,0x21415903,0x214b4d03,0x21535503,0x21535903,0x314b5303,0x334d5303,0x8401,0x9601,0x8e2102]
private def clauseWords3 : Array Nat := #[0x944b02,0x945902,0x8e5302,0x884b02,0x94215503,0x8a215303,0x8c215503,0x86215503,0x92215303,0x88214d03,0x92214b03,0x86214b03,0x861d21315305,0x464c4a525405,0x4a46225e4c5206,0x5d46403e545358936f09,0x464a5d5304,0x1c58524a5d5406,0x4a01,0x6f01,0x0]
private def clauseWords (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then clauseWords0 else clauseWords1) else (if k < 3 then clauseWords2 else clauseWords3))[i%24]?.getD 0

private def steps0 : Array Nat := #[0xa006486fd05a9f986d20dc017111dac17561ea8162c2499416b11a599a8ad2011,0xa006486f90664a223b3ada3dba34b335152b2b8fc085202f3e333e19690555411,0x9002ed750c40c3924d405ed08c9afb70b50661470b33b137951cb05cf8cad2011,0x15000acc7c6589bca8e582e0d8a219cd8a6e16c074726469666a35dbd3a0bd3f82ab09668492d2015,0xb0005663e32c4dd60bc78e1add1a599a8ad200a,0x5000130253f3c4b4621d1884645e26c90c394ce8cb2a8c075b2cd64c0c46697ec29884738fa017111dad20582eac3d502c5841b,0xc800260702678965c42a0512d4456589bd292766680bd3188a40488ec90ceb6a23b787eb48244a5a4a16,0x6c001303c3f722678965c42a0586620579a11a02fa70c7c65b858c528d2c8d66026db6f66a285556905a4a17]
private def steps (i : Nat) : Nat := steps0[i]?.getD 0

private def witnesses0 : Array Nat := #[0x6,0x16,0x26,0x36,0x46,0x56,0x65,0x65,0x65,0x76,0x86,0x96,0x96,0x96,0x96,0x96,0x96,0x95,0x95,0x1,0x1,0x1,0x1,0x1]
private def witnesses1 : Array Nat := #[0x1,0x1,0x202,0x412,0xc03,0x1282,0x207,0x207,0x207,0xc07,0xc07,0xc07,0xc07,0x417,0x627,0x837,0xa37,0xc57,0x5a,0xfa,0x17a,0x20a,0x417,0x417]
private def witnesses2 : Array Nat := #[0x417,0x207,0x207,0x207,0x417,0x627,0x417,0x207,0x207,0x207,0x207,0xc07,0xc07,0x207,0x207,0x207,0xc07,0x207,0x207,0x207,0x417,0x22190a63a1208,0x10731483104098,0x83104063a1258]
private def witnesses3 : Array Nat := #[0xe629062081288,0x12731483104088,0xc742483104058,0x204a0e6290628,0xe600443215288,0x41018a44a0e38,0x62080c54a0e48,0x63a12520c418,0x10920c41018a78,0x64298014a0e28,0xc520c41025078,0x941cc520c418,0x628c47424818]
private def witnesses (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then witnesses0 else witnesses1) else (if k < 3 then witnesses2 else witnesses3))[i%24]?.getD 0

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
  let word := steps (i-85)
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

private def checkGeometry (i : Nat) : Bool := (why i).check (EndpointCases.units choices 3) ⟨decode,db i⟩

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
private theorem checkGeometryBlock2 : Masks.RangeTrue checkGeometry 64 85 :=
  Masks.of_slice (test := checkGeometry) (first := 64) (count := 21) (by decide +kernel)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
private theorem checkLogicBlock0 : Masks.RangeTrue checkLogic 85 93 :=
  Masks.of_slice (test := checkLogic) (first := 85) (count := 8) (by decide +kernel)

theorem branch_excluded : EndpointCases.NoBranch 10 decode choices 3 :=
  EndpointCases.branch_from_blocks decode choices 3 db hint why 85 92 (by decide +kernel)
    (Masks.join checkGeometryBlock0 (Masks.join checkGeometryBlock1 checkGeometryBlock2))
    checkLogicBlock0

end W9061608.GraphResolution.Cases10.B6

