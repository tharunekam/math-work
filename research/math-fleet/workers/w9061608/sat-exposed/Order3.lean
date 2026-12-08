import LongestGeometry



namespace W9061608.GraphResolution.Exposed3



private def clauses0 : Array Nat := #[0x9502,0x2a802,0x32c02,0x352503,0x1401,0x1801,0x0]
private def clauses (i : Nat) : Nat :=
  clauses0[i]?.getD 0



private def hints0 : Array Nat := #[0x1aa4406]
private def hints (i : Nat) : Nat :=
  hints0[i]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 5 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-6)
  unpack 3 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 6 6 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 6, Satisfies σ (db i)) : False :=
  refutation db hintsAt 6 6 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Exposed3



namespace W9061608.GraphResolution.Exposed3

open W9061608.GraphResolution.LongestGeometry

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.two 0,.two 1,.two 2,.high 0,.high 1,.high 2,.covered 0,.covered 1,.covered 2]

private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused

private def marks0 : Array Nat := #[0x6,0x6,0x26,0x402,0x4408,0x4028]

private def why (i : Nat) : Reason 3 :=
  let k := i/24
  let raw := marks0[i%24]?.getD 0
  let u : Fin 3 := ⟨((raw/16)%32)%3,Nat.mod_lt _ (by decide)⟩
  let v : Fin 3 := ⟨((raw/512)%32)%3,Nat.mod_lt _ (by decide)⟩
  match raw%16 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | 7 => .cycle u v
  | _ => .expose u (unpack 5 2 (raw/512))

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase 3 6 decode db why = true := by
  decide +kernel

theorem graph_obstruction : LongestObstruction 3 := by
  intro V _ G _ real z a b rules maximal
  exact exclude_path G real z rules maximal decode db hintsAt why 6 6 (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Exposed3

