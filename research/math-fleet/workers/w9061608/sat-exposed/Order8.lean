import LongestGeometry



namespace W9061608.GraphResolution.Exposed8



private def clauses0 : Array Nat := #[0x202c3825b05,0x202c3adba05,0x202c12dba05,0x201c12dba05,0x161c12dba05,0x5c2bb03,0x1722302aebc06,0xbc5cc03,0xbd1cc03,0x18242412fbe06,0x4c2ce03,0x942ce03,0xc42ce03,0xc49ce03,0xc52ce03,0x32382b0c005,0xcc5d003,0x28243b1c205,0xa47d203,0x1b1c305b2c406,0x64bd403,0x74bd403,0xdcbd403,0xdced403]
private def clauses1 : Array Nat := #[0x142444833c606,0x8d0d603,0xa50d603,0x3664c176905,0x3664c34c805,0x3664bb4c805,0x3660bb4c805,0x3260bb4c805,0xc57c903,0x11dfbb03,0x125fbb03,0x11e0bb03,0x1260bb03,0x1261bb03,0x1262bb03,0x11e0bd03,0x1260bd03,0x11e1bd03,0x1261bd03,0x1262bd03,0x1ebb02,0x26bb02,0x13dd8503,0x27bd02]
private def clauses2 : Array Nat := #[0x14dd8f03,0x155d9703,0x13e4b103,0x1464b303,0x1564b703,0x24c702,0x2bc902,0x28b02,0x79302,0x5cc8503,0x78b02,0x79902,0x109902,0xba302,0x5dbaf03,0x10af02,0x78502,0x5c98503,0x5d28503,0x8588503,0x5ce8f03,0x108f02,0x5d48f03,0x8549703]
private def clauses3 : Array Nat := #[0x85b9703,0x59302,0x17b302,0x2d9b103,0xbd88b03,0x17a502,0x11b102,0x12b302,0x19b702,0x19a902,0x199d02,0x14b702,0x2af02,0x7b302,0x10b702,0x5a01,0x6801,0x2e0502,0x300f02,0x311702,0x322102,0x333702,0x313302,0x303102]
private def clauses4 : Array Nat := #[0x2f2f02,0x1707b103,0x18099703,0x17079703,0x170bb103,0x178bb303,0x188ea103,0x170ba103,0x1710b103,0x198bb303,0x198bb103,0x1997b103,0x151b703,0x165d4b104,0x2ea57b104,0x165d0b104,0x3cbaf03,0x858b303,0x3ceb103,0x4cbb303,0x182e0a8123206,0x1640b980e05,0x40b8b3004,0x101662b910406]
private def clauses5 : Array Nat := #[0x8171603,0xbb15c8ae8506,0x2009751175d8d88e09,0x31975c8113106,0x1744c170f05,0x182e2e3b1bb06,0x102e02,0x40befb2481181708,0xbef84488193007,0x231c22996748890160a,0x2001,0xc6ea224a249707,0x3101,0x1601,0x0]
private def clauses (i : Nat) : Nat :=
  let k := i/24
  (if k < 3 then (if k < 1 then clauses0 else (if k < 2 then clauses1 else clauses2)) else (if k < 4 then clauses3 else (if k < 5 then clauses4 else clauses5)))[i%24]?.getD 0



private def hints0 : Array Nat := #[0x18536c5d1b351f5808,0x251e505811510a5e740b2e0001570e,0x170f3a5a24024057341f1b5575580e,0x63b3a61002c025708,0x140572e0c774e7608,0x639372f0c05,0x251d164b58116d490614312c03570e,0x18460e2f6a270f55445f063b3a7a796410,0x281f580f55445a063b3a630b,0x94f7305651b221e1631580b,0x29186911517442410639375903577d7c7b3d5b7814,0xf1531072d620922241c3e580370570f,0x5d181230082d211c5822093800027f5710,0x231812300f7200025709,0x150f23186e31037057815f4c6b4e8060544d4a7e14,0x2a1145063c6f7b5b2009,0x661125133c5c260483684e0d321a361d56713f584543578218,0x5906193610332b044557261e13521b56843f583c5c8216,0x63d3c1033672a1e1147731b48843f5845825b8514]
private def hints (i : Nat) : Nat :=
  hints0[i]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 7 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-116)
  unpack 8 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 116 134 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 116, Satisfies σ (db i)) : False :=
  refutation db hintsAt 116 134 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Exposed8



namespace W9061608.GraphResolution.Exposed8

open W9061608.GraphResolution.LongestGeometry

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.edge 0 3,.edge 1 3,.edge 2 3,.edge 0 4,.edge 1 4,.edge 2 4,.edge 3 4,.edge 0 5,.edge 1 5,.edge 2 5,.edge 3 5,.edge 4 5,.edge 0 6,.edge 1 6,.edge 2 6,.edge 3 6,.edge 4 6,.edge 5 6,.edge 0 7,.edge 1 7,.edge 2 7,.edge 3 7,.edge 4 7,.edge 5 7,.edge 6 7,.two 0,.two 1,.two 2,.two 3,.two 4,.two 5,.two 6,.two 7,.high 0,.high 1,.high 2,.high 3,.high 4,.high 5,.high 6,.high 7,.covered 0,.covered 1,.covered 2,.covered 3,.covered 4,.covered 5,.covered 6,.covered 7]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def marks0 : Array Nat := #[0x6,0x6,0x6,0x6,0x6,0x5,0x16,0x15,0x15,0x26,0x25,0x25,0x25,0x25,0x25,0x36,0x35,0x46,0x45,0x56,0x55,0x55,0x55,0x55]

private def marks1 : Array Nat := #[0x66,0x65,0x65,0x76,0x76,0x76,0x76,0x76,0x75,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x202,0x203,0x403,0x413]

private def marks2 : Array Nat := #[0x803,0xa03,0x473,0x673,0xa73,0xe62,0xc73,0x207,0x207,0x407,0x207,0x207,0x207,0x207,0x207,0x207,0x407,0x407,0x407,0x407,0x807,0x807,0x807,0xa07]

private def marks3 : Array Nat := #[0xa07,0x417,0x417,0x417,0x617,0x417,0x417,0x627,0x837,0x837,0xa37,0xa47,0x207,0x207,0x207,0x8864298e08,0x31483104078,0x864298e18,0x10404298e38,0x18820298e48,0x20c41018e58,0x39483104068,0x298e3104048,0x214c7104038]

private def marks4 : Array Nat := #[0x190a6384028,0x1062398a18,0x20820298e38,0x10c80298e18,0x148311cc18,0x80a419cc28,0x28c41018e48,0x10c85018e18,0x18a4188e18,0x38c41014868,0x38820290668,0x29062384068,0x207,0x207,0x207,0xa07,0x807,0x207,0x207,0x207]

private def why (i : Nat) : Reason 8 :=
  let k := i/24
  let raw := (if k < 2 then (if k < 1 then marks0 else marks1) else (if k < 3 then marks2 else (if k < 4 then marks3 else marks4)))[i%24]?.getD 0
  let u : Fin 8 := ⟨((raw/16)%32)%8,Nat.mod_lt _ (by decide)⟩
  let v : Fin 8 := ⟨((raw/512)%32)%8,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | _ => .expose u (unpack 5 7 (raw/512))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase 8 116 decode db why = true := by
  decide +kernel

theorem graph_obstruction : LongestObstruction 8 := by
  intro V _ G _ real z a b rules maximal
  exact exclude_path G real z rules maximal decode db hintsAt why 116 134 (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Exposed8

