import Lean

/-! # Certificates excluding a sum of two natural squares

A bit at index r records that r is an allowed square residue. A valid mask
covers every square and excludes the additive inverse of each square whose
root is nonzero. The verifier visits each root modulo p once.
-/

namespace A308734Offset

/-- Compute a candidate mask by setting one bit for each square residue. -/
def maskFor (p : Nat) : Nat :=
  (List.range p).foldl (fun acc i => acc ||| (1 <<< (i^2 % p))) 0

/-- Verify a supplied residue mask directly. Soundness holds for any modulus
that passes, with no extra primality or factorization assumption. -/
def validMask (p mask : Nat) : Bool :=
  decide (0 < p) && (List.range p).all fun i =>
    let r := i^2 % p
    mask.testBit r && (i == 0 || !(mask.testBit ((p-r) % p)))

private theorem neg_residue {s t p : Nat} (hs : s < p) (ht : t < p)
    (h : (s+t)%p = 0) : t = (p-s)%p := by
  by_cases hsmall : s+t < p
  · rw [Nat.mod_eq_of_lt hsmall] at h
    have hs0 : s = 0 := by omega
    have ht0 : t = 0 := by omega
    simp [hs0, ht0]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at h
    have hspos : 0 < s := by omega
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

private theorem coord_zero {p mask x y : Nat} (hmask : validMask p mask = true)
    (h : (x^2+y^2)%p = 0) : x%p = 0 := by
  have ⟨hp, all⟩ := Bool.and_eq_true_iff.mp hmask
  have hpos : 0 < p := of_decide_eq_true hp
  have hx := List.all_eq_true.mp all (x%p) (List.mem_range.mpr (Nat.mod_lt x hpos))
  have hy := List.all_eq_true.mp all (y%p) (List.mem_range.mpr (Nat.mod_lt y hpos))
  have := (Bool.and_eq_true_iff.mp hy).1
  have hx' := (Bool.and_eq_true_iff.mp hx).2
  change mask.testBit ((y%p)^2%p) = true at this
  change ((x%p == 0) || !(mask.testBit ((p-((x%p)^2%p))%p))) = true at hx'
  rw [Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y] at h
  have hneg := neg_residue (Nat.mod_lt _ hpos) (Nat.mod_lt _ hpos) h
  rw [← hneg, this] at hx'
  simpa using hx'

/-- A modulus dividing a binary norm must divide both coordinates,
provided its certificate passes. -/
theorem dvd_coords {p mask x y : Nat} (hmask : validMask p mask = true)
    (h : (x^2+y^2)%p = 0) : p ∣ x ∧ p ∣ y := by
  exact ⟨Nat.dvd_of_mod_eq_zero (coord_zero hmask h),
         Nat.dvd_of_mod_eq_zero (coord_zero hmask (Nat.add_comm .. ▸ h))⟩

/-- Exclude a norm at m from a checked mask and exact divisibility at p. -/
theorem excludesNorm {p mask m : Nat} (hmask : validMask p mask = true)
    (hp : m % p = 0) (hpp : m % (p*p) ≠ 0) (x y : Nat) : m ≠ x^2 + y^2 := by
  intro h
  rw [h] at hp hpp
  obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ := dvd_coords hmask hp
  apply hpp
  apply Nat.mod_eq_zero_of_dvd
  exact ⟨a^2 + b^2, by grind⟩

end A308734Offset
