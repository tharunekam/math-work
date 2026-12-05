import W69Witness

/-! # A coefficient-one finite prefix, checked in the kernel -/

namespace W69WitnessExample

private def entries : Array ℕ := #[0, 1, 3, 7, 12, 20, 30, 44, 65, 80, 96, 122, 147, 181, 203, 251, 289, 360, 400, 474, 564, 592, 661, 774, 821, 915, 969, 1015, 1158, 1311, 1394, 1522, 1571]

private def p (i : Fin 33) : Fin 6145 :=
  ⟨entries[i.val]!.mod 6145, Nat.mod_lt _ (by decide)⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The first 33 original marks meet every coefficient-one cap through horizon five. -/
theorem coefficient_one_horizon_five :
    W69Compact.Prefix (fun k => 2 ^ k) (fun k => (k + 1) * (2 ^ k) ^ 2) 5 := by
  apply W69Witness.prefix_of_checkGaps _ _ _ p
  · decide +kernel
  · decide +kernel
  · decide +kernel

end W69WitnessExample
