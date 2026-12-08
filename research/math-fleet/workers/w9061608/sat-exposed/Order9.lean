import LongestGeometry



namespace W9061608.GraphResolution.Exposed9



private def clauses0 : Array Nat := #[0x1d202c3826f06,0x1d202c3b7ca06,0x1d202c137ca06,0x1d201c137ca06,0x1d161c137ca06,0x10161c137ca06,0x425c2dc04,0x765c7dc04,0x1722302b8cc06,0xf982424139ce07,0x4c2e003,0xfc2e003,0xfd8e003,0x2032382bad006,0x104ee203,0x1059e203,0x2128243bbd206,0x10c7e403,0x1b1c305bcd406,0x64be603,0x74be603,0x1194244483dd607,0x8d0e803,0x11d0e803]
private def clauses1 : Array Nat := #[0x11d1e803,0x11d4e803,0x1b3260bbed806,0x234280f9d7f06,0x234280fbfda06,0x234280ebfda06,0x23427cebfda06,0x23407cebfda06,0x21407cebfda06,0x8705dec04,0x1566cb03,0x1666cb03,0x16e6cb03,0x1567cb03,0x1568cb03,0x16e8cb03,0x1669cb03,0x16e9cb03,0x16eacb03,0x16ebcb03,0x16eccb03,0x15e8cd03,0x1569cd03,0x16e9cd03]
private def clauses2 : Array Nat := #[0x16ead103,0x26cb02,0x2ecd02,0x18658503,0x30cd02,0x31cf02,0x19658f03,0x32d102,0x31d302,0x19e59703,0x33d302,0x1a65a103,0x34d502,0x34d902,0x16e5bb03,0x1b65bb03,0x176dbb03,0x186dbf03,0x18edc103,0x196dc303,0x1a6dc703,0x2dd902,0x28b02,0x79302]
private def clauses3 : Array Nat := #[0x5cc8503,0x8518503,0x1dbf02,0x79902,0x109902,0xba302,0x10af02,0x1daf02,0x78502,0x5ce8503,0xee08503,0x5c98503,0x5d28503,0x431df8504,0xee08f03,0x108f02,0xee19703,0xee39703,0x1da102,0x59302,0x2e0bf03,0x17bf02,0x1fc302,0x1fb302]
private def clauses4 : Array Nat := #[0x18c102,0xfe3b103,0x10619d03,0x1063a903,0x19c302,0x10639d03,0x14b702,0x21c702,0x21b702,0x21a902,0x1bc702,0x2af02,0x2bb02,0x5bb02,0x5bf02,0x7b302,0x7bf02,0x9bb02,0xbc102,0xcc302,0xebb02,0x10b702,0x10c302,0x14bb02]
private def clauses5 : Array Nat := #[0x17c702,0x1bbb02,0x1dc702,0x6e01,0x7e01,0x380502,0x3b1702,0x3c2102,0x3e3b02,0x3e4702,0x3c4302,0x3b4102,0x383b02,0x1d829903,0x1e02a303,0x3a3b02,0x1c87c103,0x3c3b02,0x1c0bbf03,0x1d0bc303,0x1c10bf03,0x1d18c703,0x1e8bc303,0x1f10c103]
private def clauses6 : Array Nat := #[0x1e07c103,0x1f10bf03,0x151c303,0x3d8c703,0x14cc103,0x5d9c703,0x3dbc103,0x3d2c103,0x5d2c303,0xb0e750210406,0x4280e82c605,0x239674382bf06,0x40745874205,0x2cea00e04,0xe8b4003,0x30745a08f05,0x20b65cc3edb06,0x71660ea08406,0x3a1c585715c602e109,0xc1f3a82ba12107,0x180582b91c706,0x571601573e750490eee60b420e,0x1d1602,0x17488900a39026c309]
private def clauses7 : Array Nat := #[0x2280e8b8505,0x2efada3ba8010bc2eec905b0d,0xef0a3aefad9d042f019200c,0x1dc217750214707,0x1fb25cc2c2106,0x1de03a085d14207,0x3a01,0x201702,0x5a05b03,0x4001,0x0]
private def clauses (i : Nat) : Nat :=
  let k := i/24
  (if k < 4 then (if k < 2 then (if k < 1 then clauses0 else clauses1) else (if k < 3 then clauses2 else clauses3)) else (if k < 6 then (if k < 5 then clauses4 else clauses5) else (if k < 7 then clauses6 else clauses7)))[i%24]?.getD 0



private def hints0 : Array Nat := #[0x84e164c6e8c1b173b007c31047b0e,0xb411d1b7c05,0x1557b330b05,0x8510190a3329086b18467d24011744209b7c9a997b15,0x86b9273467d00241f675e7c01769c7b10,0x1a6a6f9378811b2c201136707c0257509d7b12,0x12960e354b902509709747880257507b10,0x1a0f424504,0x8164c5c8c1e173b767ca0754e8f0031047b12,0x49017b33083406,0x2e12657f10631e7ca0758f0aa28308494c467da1577216,0x126a65944d863c1808,0x661029120e42862a1ea408317c01a37b10,0x221268628208920176a50b0aa2467d6b8394a19f609e7b17,0x2d1567698e0d648b08,0x191053507e2f44201ba7540632510b34086b48467d7c16,0xd14395b101944298d2703931a457b0f,0x13084d6e8a231a61390370207ca97b0f,0x61207c441a3d17aa78816a950c,0x1a759103,0x13086e8a243903ac5f5d0c41451d701bab7c7b13,0x11037b2b156998768e431f675e7cad7ea8724da614,0x13084f4d6d842f3a10777107401c59584a7cae7e14,0x3012794b890d6f055a6c7b3e746d879e10]
private def hints1 : Array Nat := #[0x11055a6c7b2612797389370d641c7a4a7cb0af746d87ae17,0x1a790f38604f802810213f777183055a725652aeb17b16]
private def hints (i : Nat) : Nat :=
  let k := i/24
  (if k < 1 then hints0 else hints1)[i%24]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 7 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-153)
  unpack 8 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 153 178 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 153, Satisfies σ (db i)) : False :=
  refutation db hintsAt 153 178 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Exposed9



namespace W9061608.GraphResolution.Exposed9

open W9061608.GraphResolution.LongestGeometry

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.edge 0 3,.edge 1 3,.edge 2 3,.edge 0 4,.edge 1 4,.edge 2 4,.edge 3 4,.edge 0 5,.edge 1 5,.edge 2 5,.edge 3 5,.edge 4 5,.edge 0 6,.edge 1 6,.edge 2 6,.edge 3 6,.edge 4 6,.edge 5 6,.edge 0 7,.edge 1 7,.edge 2 7,.edge 3 7,.edge 4 7,.edge 5 7,.edge 6 7,.edge 0 8,.edge 1 8,.edge 2 8,.edge 3 8,.edge 4 8,.edge 5 8,.edge 6 8,.edge 7 8,.two 0,.two 1,.two 2,.two 3,.two 4,.two 5,.two 6,.two 7,.two 8,.high 0,.high 1,.high 2,.high 3,.high 4,.high 5,.high 6,.high 7,.high 8,.covered 0,.covered 1,.covered 2,.covered 3,.covered 4,.covered 5,.covered 6,.covered 7,.covered 8]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def marks0 : Array Nat := #[0x6,0x6,0x6,0x6,0x6,0x6,0x5,0x5,0x16,0x26,0x25,0x25,0x25,0x36,0x35,0x35,0x46,0x45,0x56,0x55,0x55,0x66,0x65,0x65]

private def marks1 : Array Nat := #[0x65,0x65,0x76,0x86,0x86,0x86,0x86,0x86,0x86,0x85,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1]

private def marks2 : Array Nat := #[0x1,0x202,0x13,0x403,0x413,0x623,0x803,0x833,0x643,0xa03,0xa43,0xc03,0xc53,0xc73,0x1002,0x1003,0x83,0x483,0x683,0x883,0xc83,0x1072,0x207,0x207]

private def marks3 : Array Nat := #[0x407,0x407,0x207,0x207,0x207,0x207,0x207,0x207,0x407,0x407,0x407,0x407,0x407,0x407,0x807,0x807,0xa07,0xa07,0xc07,0x417,0x417,0x417,0x627,0x627]

private def marks4 : Array Nat := #[0x627,0xe27,0xa37,0x837,0x837,0xa37,0xa47,0xa47,0xa47,0xc47,0xc57,0x207,0x407,0x207,0x417,0x207,0x207,0x207,0x207,0x417,0x207,0x207,0x207,0x207]

private def marks5 : Array Nat := #[0x417,0x207,0x207,0x110c8531d008,0x731483104088,0x10c8531d018,0x31040531d048,0x41882031d058,0x629062081078,0x831483104078,0x63a083104058,0x531d03104048,0x41cc520c418,0x31002531d048,0x41880131d058,0x208107314838,0x101068398a28,0x41882041cc58,0x2906241cc18,0x2080a441cc38,0x31483120e18,0x429907104038,0x500443220e68,0x818820314878]

private def marks6 : Array Nat := #[0x40044341cc58,0x810406290678,0x207,0x207,0x207,0x207,0x207,0x207,0x207]

private def why (i : Nat) : Reason 9 :=
  let k := i/24
  let raw := (if k < 3 then (if k < 1 then marks0 else (if k < 2 then marks1 else marks2)) else (if k < 5 then (if k < 4 then marks3 else marks4) else (if k < 6 then marks5 else marks6)))[i%24]?.getD 0
  let u : Fin 9 := ⟨((raw/16)%32)%9,Nat.mod_lt _ (by decide)⟩
  let v : Fin 9 := ⟨((raw/512)%32)%9,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | _ => .expose u (unpack 5 8 (raw/512))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase 9 153 decode db why = true := by
  decide +kernel

theorem graph_obstruction : LongestObstruction 9 := by
  intro V _ G _ real z a b rules maximal
  exact exclude_path G real z rules maximal decode db hintsAt why 153 178 (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Exposed9

