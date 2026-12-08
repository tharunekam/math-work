import Resolution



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

