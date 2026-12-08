import LongestGeometry



namespace W9061608.GraphResolution.Exposed5



private def clauses0 : Array Nat := #[0xe12b03,0xead603,0x4ad603,0xab5803,0x484bda04,0xecde03,0x1b65703,0x1f65703,0x14b02,0x3d302,0x3cb02,0x3c502,0x2a01,0x3201,0xb0502,0xb0f02,0xb8f02,0xe01,0x0]
private def clauses (i : Nat) : Nat :=
  clauses0[i]?.getD 0



private def hints0 : Array Nat := #[0x3438072b42c09,0x188980d4f12e2c0b]
private def hints (i : Nat) : Nat :=
  hints0[i]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 6 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-17)
  unpack 5 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 17 18 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 17, Satisfies σ (db i)) : False :=
  refutation db hintsAt 17 18 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Exposed5



namespace W9061608.GraphResolution.Exposed5

open W9061608.GraphResolution.LongestGeometry

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.edge 0 3,.edge 1 3,.edge 2 3,.edge 0 4,.edge 1 4,.edge 2 4,.edge 3 4,.two 0,.two 1,.two 2,.two 3,.two 4,.high 0,.high 1,.high 2,.high 3,.high 4,.covered 0,.covered 1,.covered 2,.covered 3,.covered 4]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def marks0 : Array Nat := #[0x6,0x6,0x6,0x16,0x26,0x46,0x1,0x1,0x207,0x207,0x207,0x407,0x110c808,0x3104048,0x10c818,0x20c418,0x1010628]

private def why (i : Nat) : Reason 5 :=
  let k := i/24
  let raw := marks0[i%24]?.getD 0
  let u : Fin 5 := ⟨((raw/16)%32)%5,Nat.mod_lt _ (by decide)⟩
  let v : Fin 5 := ⟨((raw/512)%32)%5,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | _ => .expose u (unpack 5 4 (raw/512))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase 5 17 decode db why = true := by
  decide +kernel

theorem graph_obstruction : LongestObstruction 5 := by
  intro V _ G _ real z a b rules maximal
  exact exclude_path G real z rules maximal decode db hintsAt why 17 18 (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Exposed5

