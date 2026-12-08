import LongestGeometry



namespace W9061608.GraphResolution.Exposed7



private def clauses0 : Array Nat := #[0x202c3824905,0x202c3a4ac05,0x202c124ac05,0x201c124ac05,0x161c124ac05,0x425c2ba04,0x22302a5ae05,0xcaf02,0x11af02,0x8c5bc03,0x8ccbc03,0x2424126b005,0x4c2be03,0x942be03,0x382a7b204,0x28243a8b405,0xa47c203,0xa49c203,0x1c305a9b605,0x74bc403,0x28488905505,0x28488aab805,0x284882ab805,0x284482ab805]
private def clauses1 : Array Nat := #[0x244482ab805,0x528d0c604,0xd58ad03,0xdd8ad03,0xe58ad03,0xdd9ad03,0xe59ad03,0xe5aad03,0xdd9af03,0xe59af03,0xe5aaf03,0xe5ab103,0x17ad02,0x1ead02,0xfd68503,0x1faf02,0x10d68f03,0xe56a103,0x11d6a103,0xedca103,0x10dca903,0x22b902,0x28b02,0x79302]
private def clauses2 : Array Nat := #[0x5cc8503,0x10a502,0x152a303,0x8518503,0x78b02,0x79902,0x3d4a303,0x109902,0xba302,0x78502,0x5ce8503,0x5d28503,0x108f02,0x5d48f03,0x8549703,0x59302,0xc9d02,0xca502,0x99d02,0x12a902,0x129d02,0x129302,0xea902,0x4801]
private def clauses3 : Array Nat := #[0x5401,0x250502,0x270f02,0x281702,0x292102,0x272502,0x262302,0x252102,0x1482a303,0x262102,0x282102,0x272102,0x1287a503,0x128ba503,0x138ba903,0x1487a303,0x1382a303,0x9c14ca904,0x1402a303,0x130ba903,0x2c8110404,0x80b2203,0x13c518a65969c07,0x4680b0504]
private def clauses4 : Array Nat := #[0x101602,0x625a29e71c8a07,0xba2a28022806,0x512e8900405,0x2001,0x111702,0x88b0403,0x2c2979c04,0x2201,0x0]
private def clauses (i : Nat) : Nat :=
  let k := i/24
  (if k < 2 then (if k < 1 then clauses0 else clauses1) else (if k < 3 then clauses2 else (if k < 4 then clauses3 else clauses4)))[i%24]?.getD 0



private def hints0 : Array Nat := #[0xa819ab4485082804023c80c,0xe816432e9290a1e303534802e6e4711,0x7490e03,0xf9665207c6bd6170a4b40626b405cc712,0xe166d205c4bd29a35aebc04e057eec712,0x8470603,0xf8f8a0da6183566c4285e4470e,0x222ed9c06f63ac310e4620c,0x30b09358a3a30ee42ec72dc600e,0x463de4b16ff0b79f4c9ad0aacabe63228e414,0x6c9462b214cc16c5f866f3d25108f2e4713,0x40483cc1d4ee8808,0x111563207c6ce313b9a419be45d2736512,0xd0f32aa90b630af531295bcc9c11c3c679344716]
private def hints (i : Nat) : Nat :=
  hints0[i]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 7 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-92)
  unpack 7 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 92 105 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 92, Satisfies σ (db i)) : False :=
  refutation db hintsAt 92 105 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Exposed7



namespace W9061608.GraphResolution.Exposed7

open W9061608.GraphResolution.LongestGeometry

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.edge 0 3,.edge 1 3,.edge 2 3,.edge 0 4,.edge 1 4,.edge 2 4,.edge 3 4,.edge 0 5,.edge 1 5,.edge 2 5,.edge 3 5,.edge 4 5,.edge 0 6,.edge 1 6,.edge 2 6,.edge 3 6,.edge 4 6,.edge 5 6,.two 0,.two 1,.two 2,.two 3,.two 4,.two 5,.two 6,.high 0,.high 1,.high 2,.high 3,.high 4,.high 5,.high 6,.covered 0,.covered 1,.covered 2,.covered 3,.covered 4,.covered 5,.covered 6]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def marks0 : Array Nat := #[0x6,0x6,0x6,0x6,0x6,0x5,0x16,0x15,0x15,0x15,0x15,0x26,0x25,0x25,0x36,0x46,0x45,0x45,0x56,0x55,0x66,0x66,0x66,0x66]

private def marks1 : Array Nat := #[0x66,0x65,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x1,0x202,0x203,0x403,0x413,0x803,0xc02,0xc03,0x63,0x863,0xa63,0x207,0x207]

private def marks2 : Array Nat := #[0x407,0x207,0x207,0x407,0x207,0x207,0x207,0x207,0x207,0x407,0x407,0x407,0x807,0x807,0xa07,0x417,0x417,0x417,0x627,0x627,0x627,0x827,0x837,0x443214c08]

private def marks3 : Array Nat := #[0x1483104068,0x43214c18,0x820214c38,0xc41014c48,0x1062080c58,0x10a6104038,0xc85304028,0xc520c418,0x1062004c58,0x406290628,0xc41018a48,0x820314838,0x83118a18,0xa4188c18,0x820290c38,0x182020c458,0x801314838,0x801290c38,0xc40098a48,0x405310628]

private def why (i : Nat) : Reason 7 :=
  let k := i/24
  let raw := (if k < 2 then (if k < 1 then marks0 else marks1) else (if k < 3 then marks2 else marks3))[i%24]?.getD 0
  let u : Fin 7 := ⟨((raw/16)%32)%7,Nat.mod_lt _ (by decide)⟩
  let v : Fin 7 := ⟨((raw/512)%32)%7,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | _ => .expose u (unpack 5 6 (raw/512))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase 7 92 decode db why = true := by
  decide +kernel

theorem graph_obstruction : LongestObstruction 7 := by
  intro V _ G _ real z a b rules maximal
  exact exclude_path G real z rules maximal decode db hintsAt why 92 105 (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Exposed7

