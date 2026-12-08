import SeedExponent

namespace SeedOrder

private theorem minus_one_roots {x q : Nat} (hq : 2 < q) (hd : q ∣ x + 1) :
    x % q ≠ 1 ∧ x^2 % q = 1 := by
  have one : 1 % q = 1 := Nat.mod_eq_of_lt (by omega)
  constructor
  · intro hx
    have zero := Nat.mod_eq_zero_of_dvd hd
    rw [Nat.add_mod, hx, one, Nat.mod_eq_of_lt (by omega : 1 + 1 < q)] at zero
    omega
  · cases x with
    | zero =>
      have small := Nat.le_of_dvd (by decide : 0 < 0 + 1) hd
      omega
    | succ n =>
      have ident : (n + 1)^2 = (n + 1 + 1)*n + 1 := by
        simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul]
        omega
      have mult := Nat.dvd_mul_right_of_dvd hd n
      change (n + 1)^2 % q = 1
      rw [ident, Nat.add_mod, Nat.mod_eq_zero_of_dvd mult, Nat.zero_add, Nat.mod_mod, one]

/-- A divisor greater than two of a dyadic power plus one lies one modulo
the next power of two if the base satisfies Fermat's congruence there. -/
theorem seed_residue {a k q : Nat} (hq : 2 < q) (hd : q ∣ a^(2^k) + 1)
    (fermat : a^(q-1) % q = 1) : q % 2^(k+1) = 1 := by
  obtain ⟨nonone, square⟩ := minus_one_roots hq hd
  have period := SeedExponent.power_of_two_period (by omega : 1 < q) nonone square fermat
  have pos := Nat.one_le_pow k 2 (by decide)
  have big : 1 < 2^(k+1) := by rw [Nat.pow_succ]; omega
  calc
    q % 2^(k+1) = ((q-1) + 1) % 2^(k+1) := by
      exact congrArg (fun x => x % 2^(k+1)) (by omega)
    _ = 1 := by
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd period, Nat.zero_add, Nat.mod_mod,
        Nat.mod_eq_of_lt big]

/-- In particular, every prime seed of the pure or triple level-k factor
satisfies the same dyadic residue after applying Fermat at base 53 cubed. -/
theorem cube_seed_residue {k q : Nat} (hq : 2 < q) (hd : q ∣ (53^(2^k))^3 + 1)
    (fermat : (53^3)^(q-1) % q = 1) : q % 2^(k+1) = 1 := by
  apply seed_residue hq _ fermat
  rwa [← Nat.pow_mul, Nat.mul_comm 3 (2^k), Nat.pow_mul]

end SeedOrder
