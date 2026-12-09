import Level24PrimeHalves
import OddPowerSeedLift

/-! Exact dyadic-level-24 components at the odd indices 1, 5 and 7. -/
namespace Level24ActiveComponents

abbrev base : Nat := 53 ^ (2 ^ 24)
abbrev c1 : Nat := (base + 1) / 2
abbrev c5 : Nat := (base ^ 5 + 1) / (base + 1)
abbrev c7 : Nat := (base ^ 7 + 1) / (base + 1)

private theorem base_residue : base % 22 = 9 := by
  unfold base
  exact Level24PrimeHalves.level24_residue

theorem odd_lift (x : Nat) {t : Nat} (odd : t % 2 = 1) : x + 1 ∣ x ^ t + 1 := by
  have shape : t = 2 * (t / 2) + 1 := by omega
  exact shape ▸ OddPowerSeedLift.odd_pow x (t / 2)

theorem actual_quotient (x d : Nat) (odd : d % 2 = 1) :
    (x + 1) * ((x ^ d + 1) / (x + 1)) = x ^ d + 1 :=
  (Nat.mul_comm ..).trans (Nat.div_mul_cancel (odd_lift x odd))

private theorem residues_of (x : Nat) (hx : x % 22 = 9) :
    ((x + 1) / 2) % 11 = 5 ∧ ((x ^ 5 + 1) / (x + 1)) % 11 = 9 ∧
      ((x ^ 7 + 1) / (x + 1)) % 11 = 6 :=
  Level24PrimeHalves.component_residues hx (actual_quotient x 5 (by decide))
    (actual_quotient x 7 (by decide))

theorem residues : ((base+1)/2) % 11 = 5 ∧ ((base^5+1)/(base+1)) % 11 = 9 ∧
    ((base^7+1)/(base+1)) % 11 = 6 := residues_of base base_residue

private theorem even_succ {x : Nat} (res : x % 22 = 9) : 2 ∣ x + 1 := by
  have r : x % 2 = 1 := by
    rw [← Nat.mod_mod_of_dvd x (by decide : 2 ∣ 22), res]
  exact Nat.dvd_of_mod_eq_zero (by omega)

theorem half_of_multiple {C y : Nat} (h : 2 * C ∣ y) : C ∣ y / 2 := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [hu, Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]

theorem lift_to_half {C x d t : Nat} (seed : 2 * C ∣ x ^ d + 1)
    (odd : t % 2 = 1) (divisor : d ∣ t) : C ∣ (x ^ t + 1) / 2 := by
  obtain ⟨s, hs⟩ := divisor
  have oddS : s % 2 = 1 := by
    by_cases even : s % 2 = 0
    · rw [hs, Nat.mul_mod, even, Nat.mul_zero] at odd
      contradiction
    · omega
  apply half_of_multiple
  rw [hs, Nat.pow_mul]
  exact Nat.dvd_trans seed (odd_lift (x ^ d) oddS)

theorem quotient_seed {x d : Nat} (even : 2 ∣ x + 1) (odd : d % 2 = 1) :
    2 * ((x ^ d + 1) / (x + 1)) ∣ x ^ d + 1 := by
  have h := Nat.mul_dvd_mul even (Nat.dvd_refl ((x ^ d + 1) / (x + 1)))
  rwa [actual_quotient x d odd] at h

private theorem nontrivial {C m : Nat} (res : C % 11 = m) (large : 1 < m) :
    1 < C ∧ C % 11 ≠ 1 := by
  have low := Nat.mod_le C 11
  omega

private theorem one_of (x t : Nat) (hx : x % 22 = 9) (odd : t % 2 = 1) :
    1 < (x+1)/2 ∧ (x+1)/2 % 11 ≠ 1 ∧ (x+1)/2 ∣ (x^t+1)/2 := by
  obtain ⟨large, active⟩ := nontrivial (residues_of x hx).1 (by decide)
  refine ⟨large, active, half_of_multiple ?_⟩
  have exactHalf : 2 * ((x+1)/2) = x+1 :=
    (Nat.mul_comm ..).trans (Nat.div_mul_cancel (even_succ hx))
  rw [exactHalf]
  exact odd_lift x odd

private theorem quotient_of (x d t m : Nat) (hx : x % 22 = 9) (odd : t % 2 = 1)
    (oddD : d % 2 = 1) (divisor : d ∣ t) (largeM : 1 < m)
    (res : ((x^d+1)/(x+1)) % 11 = m) :
    1 < (x^d+1)/(x+1) ∧ (x^d+1)/(x+1) % 11 ≠ 1 ∧ (x^d+1)/(x+1) ∣ (x^t+1)/2 := by
  obtain ⟨large, active⟩ := nontrivial res largeM
  exact ⟨large, active, lift_to_half (quotient_seed (even_succ hx) oddD) odd divisor⟩

theorem one {t : Nat} (odd : t % 2 = 1) :
    1 < ((base+1)/2) ∧ ((base+1)/2) % 11 ≠ 1 ∧
      ((base+1)/2) ∣ (base ^ t + 1) / 2 :=
  one_of base t base_residue odd

theorem five {t : Nat} (odd : t % 2 = 1) (divisor : 5 ∣ t) :
    1 < ((base^5+1)/(base+1)) ∧ ((base^5+1)/(base+1)) % 11 ≠ 1 ∧
      ((base^5+1)/(base+1)) ∣ (base ^ t + 1) / 2 :=
  quotient_of base 5 t 9 base_residue odd (by decide) divisor (by decide)
    (residues_of base base_residue).2.1

theorem seven {t : Nat} (odd : t % 2 = 1) (divisor : 7 ∣ t) :
    1 < ((base^7+1)/(base+1)) ∧ ((base^7+1)/(base+1)) % 11 ≠ 1 ∧
      ((base^7+1)/(base+1)) ∣ (base ^ t + 1) / 2 :=
  quotient_of base 7 t 6 base_residue odd (by decide) divisor (by decide)
    (residues_of base base_residue).2.2

end Level24ActiveComponents
