import KernelFoundations

namespace OMA.Erdos142P23.FourTermInterval.Portable23

private theorem consFamily {r : Nat × AffineCover.Certificate} {rs : List (Nat × AffineCover.Certificate)}
    (ok : accepts r = true) (tail : Family rs) : Family (r :: rs) := by
  intro x hx
  rcases List.mem_cons.mp hx with eq | rest
  · subst x
    exact accepted (w := r.1) (t := r.2) ok
  · exact tail x rest

private theorem nilFamily : Family [] := by intro r h; cases h

set_option maxHeartbeats 0 in
set_option maxRecDepth 131072 in
theorem Group612_rows : Family (decode 4 0 0x1c2922b8b260ca9d3224ff423d210680351300991f04104160a4b8589818a8e8d6247fa087a201ca06800b0a22ea43a584350845041070c48ae2c9953db2634304b6407306803513009a0f9ffd55457164c05533bdb22b430474a106801c49004bddc78b71b27b63) := by
  repeat' apply consFamily
  all_goals first | exact nilFamily | decide +kernel

theorem Group612_physical : ∀ w ∈ [32496176995747, 32496184990957, 32496201833709, 32496217562349], Continuation w := by
  intro w hw
  have members : (decode 4 0 0x1c2922b8b260ca9d3224ff423d210680351300991f04104160a4b8589818a8e8d6247fa087a201ca06800b0a22ea43a584350845041070c48ae2c9953db2634304b6407306803513009a0f9ffd55457164c05533bdb22b430474a106801c49004bddc78b71b27b63).map Prod.fst = [32496176995747, 32496184990957, 32496201833709, 32496217562349] := by decide +kernel
  rw [← members] at hw
  obtain ⟨r, hr, eqn⟩ := List.mem_map.mp hw
  exact eqn ▸ Group612_rows r hr

#print axioms Group612_physical
end OMA.Erdos142P23.FourTermInterval.Portable23
