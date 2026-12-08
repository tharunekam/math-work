import SeedResidues

namespace SeedExponent

private theorem power_of_one {x m : Nat} (hm : 1 < m) (hx : x % m = 1) (e : Nat) :
    x^e % m = 1 := by
  rw [Nat.pow_mod, hx, Nat.one_pow, Nat.mod_eq_of_lt hm]

private theorem odd_power {x m : Nat} (hm : 1 < m) (hx : x^2 % m = 1)
    {t : Nat} (ht : t % 2 = 1) : x^t % m = x % m := by
  obtain ⟨u, rfl⟩ : ∃ u, t = 2*u+1 := ⟨t/2, by omega⟩
  rw [Nat.pow_succ, Nat.pow_mul, Nat.mul_mod, power_of_one hm hx, Nat.one_mul, Nat.mod_mod]

/-- If a half-period power is a nontrivial square root of one, every
exponent giving remainder one is divisible by the full power-of-two period. -/
theorem power_of_two_period {a m k s : Nat} (hm : 1 < m)
    (half : a^(2^k) % m ≠ 1) (square : (a^(2^k))^2 % m = 1)
    (period : a^s % m = 1) : 2^(k+1) ∣ s := by
  have step (j : Nat) (hj : j ≤ k) (prev : 2^j ∣ s) : 2^(j+1) ∣ s := by
    obtain ⟨t, ht⟩ := prev
    by_cases even : t % 2 = 0
    · obtain ⟨u, hu⟩ := Nat.dvd_of_mod_eq_zero even
      exact ⟨u, by rw [ht, hu, Nat.pow_succ, Nat.mul_assoc]⟩
    · have odd : t % 2 = 1 := by omega
      have eqexp : s * 2^(k-j) = 2^k * t := by
        rw [ht, Nat.mul_right_comm, ← Nat.pow_add, Nat.add_sub_of_le hj]
      have h := power_of_one hm period (2^(k-j))
      rw [← Nat.pow_mul, eqexp, Nat.pow_mul, odd_power hm square odd] at h
      exact False.elim (half h)
  have reach (j : Nat) (hj : j ≤ k+1) : 2^j ∣ s := by
    induction j with
    | zero => simp
    | succ i ih =>
      exact step i (by omega) (ih (by omega))
  exact reach (k+1) (Nat.le_refl _)

private theorem half_residue : 53^(2^15) % 262144 = 131073 := by
  have small : SeedResidues.squareMod 53 262144 15 = 131073 := by decide +kernel
  exact Eq.trans (SeedResidues.squareMod_eq 53 262144 15).symm small

private theorem square_residue {x : Nat} (h : x % 262144 = 131073) : x^2 % 262144 = 1 := by
  rw [Nat.pow_mod, h]

/-- The base 53 has full order 65536 among its powers modulo 262144. -/
theorem exponent_dvd {s : Nat} (h : 2^18 ∣ 53^s - 1) : 65536 ∣ s := by
  change 262144 ∣ 53^s - 1 at h
  have pos : 0 < 53^s := Nat.pow_pos (by decide)
  have period : 53^s % 262144 = 1 := by omega
  have half := half_residue
  have nonone : 53^(2^15) % 262144 ≠ 1 := by omega
  have square := square_residue half
  have result := @power_of_two_period 53 262144 15 s (by decide) nonone square period
  exact result

end SeedExponent
