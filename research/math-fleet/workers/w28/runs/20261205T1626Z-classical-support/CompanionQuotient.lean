import Mathlib

namespace MathFleet.W28.CompanionQuotient

/-- All common divisors of n and φ(n) divide the unit difference. -/
private theorem coprime_of_companion (n : ℕ) (hc : n.totient ∣ n + 1) :
    n.Coprime n.totient := by
  change n.gcd n.totient = 1
  have hleft := Nat.gcd_dvd_left n n.totient
  have hright := (Nat.gcd_dvd_right n n.totient).trans hc
  have hunit : n.gcd n.totient ∣ 1 := (Nat.dvd_add_right hleft).mp hright
  simpa using hunit

private theorem squarefree_of_companion (n : ℕ) (hc : n.totient ∣ n + 1) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hs
  have hp2 : (p*p).totient = p*(p-1) := by
    simpa [pow_two] using Nat.totient_prime_pow_succ hp 1
  have hphi : p ∣ (p*p).totient := ⟨p-1, hp2⟩
  have hn : p ∣ n := (show p ∣ p*p from ⟨p, rfl⟩).trans hs
  have hsucc := (hphi.trans (Nat.totient_dvd_of_dvd hs)).trans hc
  have hunit : p ∣ 1 := (Nat.dvd_add_right hn).mp hsucc
  exact (not_le_of_gt hp.one_lt) (Nat.le_of_dvd (by decide : 0 < 1) hunit)

private theorem odd_of_companion (n : ℕ) (hn : 2 < n) (hc : n.totient ∣ n+1) :
    n % 2 = 1 := by
  obtain ⟨t, ht⟩ := Nat.totient_even hn
  have ht2 : 2 ∣ n.totient := ⟨t, by omega⟩
  have hsucc := ht2.trans hc
  omega

private theorem predecessor_dvd (n p : ℕ) (hc : n.totient ∣ n+1)
    (hp : p.Prime) (hn : p ∣ n) : p-1 ∣ n+1 := by
  simpa only [Nat.totient_prime hp] using (Nat.totient_dvd_of_dvd hn).trans hc

/-- Includes zero as well as the even exceptional solution 2. -/
private theorem small_companion (n : ℕ) (hsmall : n < 25) :
    n.totient ∣ n+1 ↔ n=1 ∨ n=2 ∨ n=3 ∨ n=15 := by
  interval_cases n <;> decide +kernel

/-- Integer form of the 25/72 Euler-ratio criterion. -/
private theorem quotient_two (n : ℕ) (hn : 2 < n) (hc : n.totient ∣ n+1)
    (hratio : 25*n ≤ 72*n.totient) : 2*n.totient = n+1 := by
  by_cases hsmall : n < 25
  · rcases (small_companion n hsmall).mp hc with h | h | h | h
    all_goals subst n
    all_goals first | omega | decide +kernel
  have hupper : n + 1 < 3 * n.totient := by omega
  obtain ⟨k,hk⟩ := hc
  have hle := Nat.totient_le n
  have hkmin : 2 ≤ k := by
    by_contra! h
    interval_cases k <;> simp at hk <;> omega
  have hkmax : k ≤ 2 := by
    by_contra! h
    have hm := Nat.mul_le_mul_left n.totient (show 3 ≤ k by omega)
    omega
  have hk2 : k = 2 := by omega
  subst k
  simpa [Nat.mul_comm] using hk.symm

private theorem totient_three : (3 : ℕ).totient = 2 := by decide +kernel

/-- Both unit-defect equations force the coprimality needed for multiplication by 3. -/
private theorem triple_transfer (m : ℕ) :
    2*(3*m).totient = 3*m+1 ↔ 4*m.totient = 3*m+1 := by
  constructor
  · intro h
    have hc : (3*m).totient ∣ 3*m+1 := ⟨2, by simpa [Nat.mul_comm] using h.symm⟩
    have hcop : Nat.Coprime 3 m :=
      Nat.coprime_of_squarefree_mul (squarefree_of_companion (3*m) hc)
    rw [Nat.totient_mul hcop, totient_three] at h
    omega
  · intro h
    have hprime : Nat.Prime 3 := by decide
    have hnot : ¬ 3 ∣ m := by
      rintro ⟨t, rfl⟩
      by_cases ht : 3 ∣ t
      · obtain ⟨u, hu⟩ := ht
        have h9 : 9 ∣ 3*t := ⟨u, by omega⟩
        have h6 := Nat.totient_dvd_of_dvd h9
        rw [show (9 : ℕ).totient = 6 by decide +kernel] at h6
        omega
      · have hcop : Nat.Coprime 3 t := hprime.coprime_iff_not_dvd.mpr ht
        rw [Nat.totient_mul hcop, totient_three] at h
        have hu := Nat.totient_le t
        omega
    have hcop : Nat.Coprime 3 m := hprime.coprime_iff_not_dvd.mpr hnot
    rw [Nat.totient_mul hcop, totient_three]
    omega

private theorem unique_triple_preimage (n : ℕ) :
    (3 ∣ n ∧ 2*n.totient = n+1) ↔
      ∃! m : ℕ, n=3*m ∧ 4*m.totient = 3*m+1 := by
  constructor
  · rintro ⟨⟨m,rfl⟩,h⟩
    refine ⟨m, ⟨rfl, (triple_transfer m).mp h⟩, ?_⟩
    intro y hy
    have he : 3*m = 3*y := hy.1
    omega
  · rintro ⟨m, ⟨hm,h⟩, _⟩
    subst n
    exact ⟨⟨m,rfl⟩, (triple_transfer m).mpr h⟩

theorem companion_quotient_packet :
    (∀ n : ℕ, n.totient ∣ n+1 → n.Coprime n.totient ∧ Squarefree n) ∧
    (∀ n : ℕ, 2 < n → n.totient ∣ n+1 → n % 2 = 1) ∧
    (∀ n p : ℕ, n.totient ∣ n+1 → p.Prime → p ∣ n → p-1 ∣ n+1) ∧
    (∀ n : ℕ, n < 25 → (n.totient ∣ n+1 ↔ n=1 ∨ n=2 ∨ n=3 ∨ n=15)) ∧
    (∀ n : ℕ, 2 < n → n.totient ∣ n+1 → 25*n ≤ 72*n.totient →
      2*n.totient = n+1) ∧
    (∀ m : ℕ, 2*(3*m).totient = 3*m+1 ↔ 4*m.totient = 3*m+1) ∧
    (∀ n : ℕ, (3 ∣ n ∧ 2*n.totient = n+1) ↔
      ∃! m : ℕ, n=3*m ∧ 4*m.totient = 3*m+1) :=
  ⟨fun n hc => ⟨coprime_of_companion n hc, squarefree_of_companion n hc⟩,
   odd_of_companion, predecessor_dvd, small_companion, quotient_two, triple_transfer, unique_triple_preimage⟩

end MathFleet.W28.CompanionQuotient
