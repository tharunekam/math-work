import OffsetMaskTable

#print axioms A308734Offset.dvd_coords
#print axioms A308734Offset.excludesNorm
#print axioms A308734Offset.validMask_of_mem

example {m p mask : Nat} (hs : (p, mask) ∈ A308734Offset.certifiedMasks)
    (hp : m % p = 0) (h2 : m % (p*p) ≠ 0) :
    ¬ ∃ x y : Nat, m = x^2+y^2 := by
  intro h
  obtain ⟨x, y, hxy⟩ := h
  exact A308734Offset.excludesNorm (A308734Offset.validMask_of_mem hs) hp h2 x y hxy
