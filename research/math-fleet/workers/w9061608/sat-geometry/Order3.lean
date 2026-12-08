import Geometry



namespace W9061608.GraphResolution.Hamilton3



private def clauses0 : Array Nat := #[0x801,0xa01,0xc01,0x356903,0x0]
private def clauses (i : Nat) : Nat :=
  clauses0[i]?.getD 0



private def hints0 : Array Nat := #[0x68804]
private def hints (i : Nat) : Nat :=
  hints0[i]?.getD 0



private def unpack (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | k+1, x => (x % (2^width)) :: unpack width k (x >>> width)

private def db (i : Nat) : Clause :=
  let c := clauses i
  (unpack 5 (c%256) (c>>>8)).map literal

private def hintsAt (i : Nat) : List Nat :=
  let h := hints (i-4)
  unpack 3 (h%256) (h>>>8)

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem audited : audit db hintsAt 4 4 = true := by
  decide +kernel

theorem incompatible (σ : Nat → Bool) (initial : ∀ i < 4, Satisfies σ (db i)) : False :=
  refutation db hintsAt 4 4 (by decide +kernel) audited σ initial

end W9061608.GraphResolution.Hamilton3


namespace W9061608.GraphResolution.Hamilton3
open W9061608.GraphResolution.Geometry

private def alphabet : Array Feature := #[.unused,.edge 0 1,.edge 0 2,.edge 1 2,.two 0,.two 1,.two 2,.high 0,.high 1,.high 2]
private def decode (i : Nat) : Feature := alphabet[i]?.getD .unused
private def pages : Array Nat := #[0x805801c006]
private def why (i : Nat) : Reason 3 :=
  let raw := ((pages[i/16]?.getD 0) >>> (13*(i%16))) % 8192
  let u : Fin 3 := ⟨((raw/8)%32)%3,Nat.mod_lt _ (by decide)⟩
  let v : Fin 3 := ⟨((raw/256)%32)%3,Nat.mod_lt _ (by decide)⟩
  match raw%8 with
  | 0 => .absent u v
  | 1 => .three
  | 2 => .adjacent u v
  | 3 => .near u v
  | 4 => .independent u v
  | 5 => .over u
  | 6 => .short u
  | _ => .cycle u v

set_option maxRecDepth 262144 in
set_option maxHeartbeats 0 in
private theorem rules_checked : checkBase 3 4 decode db why = true := by
  decide +kernel

theorem graph_obstruction : SpanningObstruction 3 := by
  intro V _ G _ real z a b rules spans
  exact exclude_path G real z rules spans decode db hintsAt why 4 4 (by decide +kernel) rules_checked audited

end W9061608.GraphResolution.Hamilton3
