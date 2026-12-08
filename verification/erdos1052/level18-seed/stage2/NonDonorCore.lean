import SeedOrder

namespace NonDonorCore

/-- A square root of the seed base with Fermat period forces one further
power of two in the modulus minus one. -/
theorem square_forces_next_residue {a b p k : Nat} (large : 2 < p)
    (seed : p ∣ b^(2^k) + 1) (square : a^2 % p = b % p)
    (fermat : a^(p-1) % p = 1) : p % 2^(k+2) = 1 := by
  have eqn : a^(2^(k+1)) % p = b^(2^k) % p := by
    rw [Nat.pow_succ, Nat.mul_comm (2^k) 2, Nat.pow_mul,
      Nat.pow_mod (a^2), square, ← Nat.pow_mod]
  have lifted : p ∣ a^(2^(k+1)) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, eqn, ← Nat.add_mod]
    exact Nat.mod_eq_zero_of_dvd seed
  exact SeedOrder.seed_residue (k := k+1) large lifted fermat

/-- In the distinguished level-18 class the base 53 cannot have such a square root. -/
theorem no_fermat_square {p a : Nat} (seed : p ∣ 53^(2^18) + 1)
    (res : p % 1048576 = 524289) (square : a^2 % p = 53 % p)
    (fermat : a^(p-1) % p = 1) : False := by
  have bound := Nat.mod_le p 1048576
  rw [res] at bound
  have large := Nat.lt_of_lt_of_le (by decide : 2 < 524289) bound
  have h := @square_forces_next_residue a 53 p 18 large seed square fermat
  change p % 1048576 = 1 at h
  exact (by decide : (524289 : Nat) ≠ 1) (res.symm.trans h)

end NonDonorCore
