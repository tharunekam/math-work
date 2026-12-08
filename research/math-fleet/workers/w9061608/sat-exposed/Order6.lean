import LongestGeometry



namespace W9061608.GraphResolution.Exposed6



private def clauses0 : Array Nat := #[0x2c3823904,0x2c39ca004,0x2c11ca004,0x1c11ca004,0x3029da204,0x2411ea404,0x4c2b003,0x3829fa604,0x243a0a804,0x3860b4304,0x38621aa04,0x305a1aa04,0xad1a103,0x9d2a103,0xa53a103,0x9d2a303,0xa53a303,0x11a102,0xc508503,0xad09703,0x28b02,0x79302,0x5cc8503,0x78b02]
private def clauses1 : Array Nat := #[0x5ce8b03,0x79902,0x78502,0x5ce8503,0x5c98503,0x5ce8f03,0xc9d02,0xc9302,0xc8b02,0x3801,0x4201,0x1d0502,0x1f0f02,0x201702,0x1e1902,0x1d1702,0x10029903,0x1e1702,0x1f1702,0xe879d03,0xf829903,0xb0e02,0x1601,0xf01]
private def clauses2 : Array Nat := #[0xc2102,0x1801,0x0]
private def clauses (i : Nat) : Nat :=
  let k := i/24
  (if k < 1 then clauses0 else (if k < 2 then clauses1 else clauses2))[i%24]?.getD 0



private def hints0 : Array Nat := #[0xe2064a81deb045230110610f,0x117ac930b66209ab610c,0xf1dd90555aa446579ee0d,0x60a893127b9108,0x1021c9476eab845230ef8700f,0x3477a0a857e60ef5aec610e]
private def hints (i : Nat) : Nat :=
  hints0[i]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 7 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-45)
  unpack 6 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 45 50 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 45, Satisfies σ (db i)) : False :=
  refutation db hintsAt 45 50 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Exposed6



namespace W9061608.GraphResolution.Exposed6

open W9061608.GraphResolution.LongestGeometry

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.edge 0 3,.edge 1 3,.edge 2 3,.edge 0 4,.edge 1 4,.edge 2 4,.edge 3 4,.edge 0 5,.edge 1 5,.edge 2 5,.edge 3 5,.edge 4 5,.two 0,.two 1,.two 2,.two 3,.two 4,.two 5,.high 0,.high 1,.high 2,.high 3,.high 4,.high 5,.covered 0,.covered 1,.covered 2,.covered 3,.covered 4,.covered 5]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def marks0 : Array Nat := #[0x6,0x6,0x6,0x6,0x16,0x26,0x25,0x36,0x46,0x56,0x56,0x56,0x1,0x1,0x1,0x1,0x1,0x202,0x403,0xa02,0x207,0x207,0x407,0x207]

private def marks1 : Array Nat := #[0x207,0x207,0x407,0x407,0x407,0x807,0x417,0x417,0x617,0x22190a08,0x83104058,0x2190a18,0x41010a38,0x62080a48,0x64284028,0x520c418,0x62004a48,0x20290628,0x41014838,0x428c418,0x40094838]

private def why (i : Nat) : Reason 6 :=
  let k := i/24
  let raw := (if k < 1 then marks0 else marks1)[i%24]?.getD 0
  let u : Fin 6 := ⟨((raw/16)%32)%6,Nat.mod_lt _ (by decide)⟩
  let v : Fin 6 := ⟨((raw/512)%32)%6,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | _ => .expose u (unpack 5 5 (raw/512))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase 6 45 decode db why = true := by
  decide +kernel

theorem graph_obstruction : LongestObstruction 6 := by
  intro V _ G _ real z a b rules maximal
  exact exclude_path G real z rules maximal decode db hintsAt why 45 50 (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Exposed6

