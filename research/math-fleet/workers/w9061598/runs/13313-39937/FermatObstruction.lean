import CofactorFermat
import ElementaryWitnesses

namespace E1052Simultaneous

private theorem dvd_sub_one_of_mod_one {x d : Nat} (h : x % d = 1) : d ∣ x - 1 := by
  refine ⟨x / d, ?_⟩
  have eq := Nat.div_add_mod x d
  rw [h] at eq
  omega

private theorem prime_minus_one_dvd_power_minus_one {p : Nat} (hp : 2 < p) (k : Nat) :
    p - 1 ∣ p ^ k - 1 := by
  have hsmall : 1 < p - 1 := by omega
  have he : p = 1 + (p - 1) := by omega
  have hmod : p % (p - 1) = 1 := by
    calc p % (p - 1) = (1 + (p - 1)) % (p - 1) := congrArg (· % (p - 1)) he
         _ = 1 := by rw [Nat.add_mod_right, Nat.mod_eq_of_lt hsmall]
  apply dvd_sub_one_of_mod_one
  rw [Nat.pow_mod, hmod, Nat.one_pow, Nat.mod_eq_of_lt hsmall]

/-- A single Fermat gcd can discard every prime-power representation at once. -/
theorem not_power_of_fermat {m p k : Nat} (hm : 1 < m) (hp : 2 < p)
    (fermat : 2 ^ (p - 1) % p = 1)
    (hg : Nat.gcd m ((2 ^ (m - 1) % m) - 1) = 1) : m ≠ p ^ k := by
  intro he
  have hk : k ≠ 0 := by
    intro h
    rw [h, Nat.pow_zero] at he
    omega
  have hpm : p ∣ m := by
    rw [he]
    cases k with
    | zero => exact (hk rfl).elim
    | succ t => exact ⟨p ^ t, (Nat.pow_succ p t).trans (Nat.mul_comm _ _)⟩
  obtain ⟨t, ht⟩ : p - 1 ∣ m - 1 := he ▸ prime_minus_one_dvd_power_minus_one hp k
  have hrem : (2 ^ (m - 1) % m) % p = 1 := by
    rw [Nat.mod_mod_of_dvd _ hpm, ht, Nat.pow_mul, Nat.pow_mod, fermat,
      Nat.one_pow, Nat.mod_eq_of_lt (by omega)]
  have hcommon := Nat.dvd_gcd hpm (dvd_sub_one_of_mod_one hrem)
  rw [hg] at hcommon
  have := Nat.eq_one_of_dvd_one hcommon
  omega

#print axioms not_power_of_fermat

end E1052Simultaneous
