import ResidualEven2c4dSupply

/-!
# Even binary exponents in the Erdős 1052 stripped Euler equation

Write a = d·u with u odd. The Fermat component 2^d+1 supplies primes in S,
and their successors constrain the sole exceptional odd prime q.
-/

namespace ResidualEven2c4d

variable {a q b j u : ℕ} {S : Finset ℕ}

/-- For exponents 4 modulo 8 the factor 17 supplies two copies of 3. -/
theorem Balance.four_forces_three (B : Balance a q b j S) (ha : a = 4*u)
    (hu : Odd u) : q = 3 := by
  by_contra h
  have seed : 17 ∈ S := B.seed ha hu (by norm_num) (by decide)
  exact B.no_successor_square seed Nat.prime_three (by decide) h (by decide)

/-- For exponents 8 modulo 16 the only possible distinguished primes are
3, 11 and 43. The chain 257, 43, 11 supplies 3 twice. -/
theorem Balance.eight_forces (B : Balance a q b j S) (ha : a = 8*u)
    (hu : Odd u) : q = 3 ∨ q = 11 ∨ q = 43 := by
  by_contra! h
  have p257 : 257 ∈ S := B.seed ha hu (by norm_num) (by decide)
  have p43 : 43 ∈ S := B.successor p257 (by norm_num) (by decide) h.2.2 (by decide)
  have p11 : 11 ∈ S := B.successor p43 (by norm_num) (by decide) h.2.1 (by decide)
  have bad := B.unique_supplier p257 p11 Nat.prime_three (by decide) h.1 (by decide) (by decide)
  exact (by decide : (257 : ℕ) ≠ 11) bad

/-- For exponents 16 modulo 32 the factor 65537 supplies two copies of 3. -/
theorem Balance.sixteen_forces_three (B : Balance a q b j S) (ha : a = 16*u)
    (hu : Odd u) : q = 3 := by
  by_contra h
  have seed : 65537 ∈ S := B.seed ha hu (by norm_num) (by decide)
  exact B.no_successor_square seed Nat.prime_three (by decide) h (by decide)

private theorem first_arm (B : Balance a q b j S) (ha : a = 32*u) (hu : Odd u) :
    q = 3 ∨ q = 107 := by
  by_contra! h
  have p641 : 641 ∈ S := B.seed ha hu (by norm_num) (by decide)
  have p107 : 107 ∈ S := B.successor p641 (by norm_num) (by decide) h.2 (by decide)
  exact B.no_successor_square p107 Nat.prime_three (by decide) h.1 (by decide)

/-- No exponent 32 modulo 64 satisfies the stripped balance, for any q and
any support size. The 641 branch forces q=3 or 107. With either choice the
other Fermat factor produces two distinct successors divisible by 5. -/
theorem Balance.thirtytwo_impossible (B : Balance a q b j S) (ha : a = 32*u)
    (hu : Odd u) : False := by
  have qchoices := first_arm B ha hu
  have p₀ : 6700417 ∈ S := B.seed ha hu (by norm_num) (by decide)
  have p₁ : 3350209 ∈ S := B.successor p₀ (by norm_num) (by decide) (by omega) (by decide)
  have p₂ : 335021 ∈ S := B.successor p₁ (by norm_num) (by decide) (by omega) (by decide)
  have p₃ : 55837 ∈ S := B.successor p₂ (by norm_num) (by decide) (by omega) (by decide)
  have p₄ : 27919 ∈ S := B.successor p₃ (by norm_num) (by decide) (by omega) (by decide)
  have bad := B.unique_supplier p₁ p₄ (by norm_num : Nat.Prime 5) (by decide) (by omega)
    (by decide) (by decide)
  exact (by decide : (3350209 : ℕ) ≠ 27919) bad

end ResidualEven2c4d
