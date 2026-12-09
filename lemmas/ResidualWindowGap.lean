import Mathlib.Data.Nat.Prime.Defs

namespace ResidualWindowGap

/-- Every prime factor is exceptional for the indicated branch or at least 4099. -/
def PrimeWindow (p k : ℕ) : Prop :=
  ∀ r : ℕ, r.Prime → r ∣ k → (p = 2657 ∧ r = 2659) ∨ 4099 ≤ r

/-- Use the old prime profile and the finite obstructions only at their stated ranges. -/
theorem combine {p k : ℕ}
    (prior : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r ∧ (r % 8 = 3 ∨ 4096 < r))
    (window : ∀ r : ℕ, r.Prime → r ∣ k → 127 < r → r ≤ 4096 → r % 8 = 3 →
      p = 2657 ∧ r = 2659) : PrimeWindow p k := by
  intro r hr hd
  obtain ⟨lo, rem⟩ := prior r hr hd
  by_cases hi : r ≤ 4096
  · exact Or.inl (window r hr hd lo hi (rem.resolve_right (Nat.not_lt.mpr hi)))
  · right
    have composite97 : r ≠ 4097 := by
      rintro rfl
      have bad := hr.eq_one_or_self_of_dvd 17 ⟨241,rfl⟩
      omega
    have composite98 : r ≠ 4098 := by
      rintro rfl
      have bad := hr.eq_one_or_self_of_dvd 2 ⟨2049,rfl⟩
      omega
    omega

/-- If the least factor is 2659 then all cases of its complementary cofactor,
including a repeated factor of 2659, are retained. -/
theorem least_factor_cases {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k) :
    k = 1 ∨ (4099 ≤ k.minFac ∧ 4099 ≤ k) ∨
      (p = 2657 ∧ k.minFac = 2659 ∧ (k = 2659 ∨ 2659^2 ∣ k ∨
        ∃ t : ℕ, k = 2659*t ∧ 4099 ≤ t.minFac ∧ 4099 ≤ t)) := by
  by_cases one : k = 1
  · exact Or.inl one
  have kd := Nat.minFac_dvd k
  have kl := Nat.le_of_dvd pos kd
  rcases win k.minFac (Nat.minFac_prime one) kd with ⟨ep, ef⟩ | large
  · rw [ef] at kd
    obtain ⟨t, eq⟩ := kd
    refine Or.inr (Or.inr ⟨ep, ef, ?_⟩)
    by_cases unit : t = 1
    · exact Or.inl (by simpa [unit] using eq)
    have pt : 0 < t := by omega
    have td : t ∣ k := eq ▸ dvd_mul_left t 2659
    have fd := Nat.minFac_dvd t
    rcases win t.minFac (Nat.minFac_prime unit) (fd.trans td) with ⟨_, e⟩ | large
    · rw [e] at fd
      refine Or.inr (Or.inl ?_)
      change 2659 * 2659 ∣ k
      rw [eq]
      exact Nat.mul_dvd_mul_left 2659 fd
    · exact Or.inr (Or.inr ⟨t, eq, large, large.trans (Nat.le_of_dvd pt fd)⟩)
  · exact Or.inr (Or.inl ⟨large, large.trans kl⟩)

/-- The two possible small cofactors are exact. -/
theorem cofactor_gap {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k) :
    k = 1 ∨ (p = 2657 ∧ k = 2659) ∨ 4099 ≤ k := by
  rcases least_factor_cases pos win with h | ⟨_,h⟩ | ⟨ep,_,h | hs | ⟨t,eq,_,ht⟩⟩
  · exact Or.inl h
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl ⟨ep,h⟩)
  · have bound := Nat.le_of_dvd pos hs
    exact Or.inr (Or.inr (by omega))
  · exact Or.inr (Or.inr (by omega))

/-- Eliminating the lone exceptional divisor gives the common least-factor gap. -/
theorem no_exception {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k)
    (no : ¬ (p = 2657 ∧ 2659 ∣ k)) : k = 1 ∨ (4099 ≤ k.minFac ∧ 4099 ≤ k) := by
  rcases least_factor_cases pos win with unit | large | ⟨ep, ef, _⟩
  · exact Or.inl unit
  · exact Or.inr large
  · exact (no ⟨ep, ef ▸ Nat.minFac_dvd k⟩).elim

/-- The square obstruction converts a surviving exceptional divisor into an
exact single factor. Its complement is either one or has a large least prime. -/
theorem exceptional_gap {p k : ℕ} (pos : 0 < k) (win : PrimeWindow p k)
    (exceptional : 2659 ∣ k) (square : ¬2659^2 ∣ k) :
    p = 2657 ∧ (k = 2659 ∨ ∃ t : ℕ,
      k = 2659*t ∧ 4099 ≤ t.minFac ∧ 4099 ≤ t ∧ 10899241 ≤ k) := by
  have low := Nat.minFac_le_of_dvd (by decide : 2 ≤ 2659) exceptional
  rcases least_factor_cases pos win with u | ⟨big,_⟩ | ⟨ep,_,one | sq | ⟨t,eq,hm,ht⟩⟩
  · have le := Nat.le_of_dvd pos exceptional
    omega
  · omega
  · exact ⟨ep, Or.inl one⟩
  · exact (square sq).elim
  · exact ⟨ep, Or.inr ⟨t, eq, hm, ht, by omega⟩⟩

/-- Binary valuations in the two distinguished branches. -/
theorem valuation_2657 {a k : ℕ} (b : a = 2*(2657*k)) (pos : 0 < k)
    (w : PrimeWindow 2657 k) : a = 5314 ∨ a = 14129926 ∨ 21782086 ≤ a := by
  rcases cofactor_gap pos w with u | ⟨_,e⟩ | high <;> omega

theorem valuation_3761 {a k : ℕ} (b : a = 2*(3761*k)) (pos : 0 < k)
    (w : PrimeWindow 3761 k) : a = 7522 ∨ 30832678 ≤ a := by
  rcases cofactor_gap pos w with u | ⟨e,_⟩ | high <;> omega

/-- Classify all small prime divisors of the odd exponent, before choosing
either residual prime branch. Each premise has only its original range. -/
theorem prime_support {r : ℕ} (small : r ≤ 127 → r = 3)
    (res : r % 8 = 1 ∨ r % 8 = 3)
    (ones : r % 8 = 1 → r = 2657 ∨ r = 3761)
    (threes : 127 < r → r % 8 = 3 → r = 2659) :
    r = 3 ∨ r = 2657 ∨ r = 2659 ∨ r = 3761 := by
  by_cases lo : r ≤ 127
  · exact Or.inl (small lo)
  rcases res with one | three
  · rcases ones one with a | b
    · exact Or.inr (Or.inl a)
    · exact Or.inr (Or.inr (Or.inr b))
  · exact Or.inr (Or.inr (Or.inl (threes (by omega) three)))

end ResidualWindowGap

