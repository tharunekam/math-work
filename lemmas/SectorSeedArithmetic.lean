import Level24PrimeHalves

/-! Elementary factor selection from the canonical odd component facts. -/
namespace SectorSeedArithmetic

theorem select {C R n : Nat} (large : 1 < C) (active : C % 11 ≠ 1)
    (sector : C ∣ R) (primary : R ∣ n) (odd : R % 2 = 1)
    (no3 : ¬ 3 ∣ R) (no5 : ¬ 5 ∣ R) (no53 : ¬ 53 ∣ R) :
    ∃ p : Nat, ModThreeElementary.IsPrime p ∧ p ∣ C ∧ p ∣ n ∧
      p % 11 ≠ 1 ∧ 5 < p ∧ p ≠ 53 := by
  obtain ⟨p, prime, divides, nonone⟩ := Level24PrimeHalves.prime_divisor_nonone C large active
  have inR := Nat.dvd_trans divides sector
  have ne2 : p ≠ 2 := by
    intro eq
    have even : 2 ∣ R := eq ▸ inR
    have := Nat.mod_eq_zero_of_dvd even
    omega
  have ne3 : p ≠ 3 := fun eq => no3 (eq ▸ inR)
  have ne5 : p ≠ 5 := fun eq => no5 (eq ▸ inR)
  have ne4 : p ≠ 4 := by
    intro eq
    rcases prime.2 2 2 (by omega) with h | h <;> omega
  have two := prime.1
  exact ⟨p, prime, divides, Nat.dvd_trans inR primary, nonone, by omega,
    fun eq => no53 (eq ▸ inR)⟩

end SectorSeedArithmetic
