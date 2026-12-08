module
prelude
public import Init.Data.Nat.Div.Lemmas
public import Init.Data.Nat.Lemmas
public import Init.Omega
public import Init.Classical
public import Init.RCases
public import Init.ByCases

public section

namespace ModThreeElementary

/-- Primality expressed by the absence of nontrivial factor pairs. -/
@[expose] def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p = a * b → a = 1 ∨ b = 1

/-- Extract a prime divisor congruent to two by descent on a factorization. -/
theorem exists_prime_two (M : Nat) : M % 3 = 2 →
    ∃ p : Nat, IsPrime p ∧ p ∣ M ∧ p % 3 = 2 := by
  refine Nat.strongRecOn M ?_
  intro N ih hn
  have hN : 2 ≤ N := by omega
  by_cases h : ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ N = a * b
  · obtain ⟨a, b, ha, hb, hab⟩ := h
    have alower := Nat.mul_le_mul_left a hb
    have blower := Nat.mul_le_mul_right b ha
    have alt : a < N := by omega
    have blt : b < N := by omega
    have hprod := hn
    rw [hab, Nat.mul_mod] at hprod
    by_cases hra : a % 3 = 2
    · obtain ⟨p, hp, hd, hr⟩ := ih a alt hra
      exact ⟨p, hp, Nat.dvd_trans hd (hab ▸ Nat.dvd_mul_right a b), hr⟩
    · have ha01 : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have hb2 : b % 3 = 2 := by
        rcases ha01 with hzero | hone
        · simp [hzero] at hprod
        · simpa [hone] using hprod
      obtain ⟨p, hp, hd, hr⟩ := ih b blt hb2
      exact ⟨p, hp, Nat.dvd_trans hd (hab ▸ Nat.dvd_mul_left b a), hr⟩
  · refine ⟨N, ⟨hN, ?_⟩, Nat.dvd_refl N, hn⟩
    intro a b hab
    by_cases ha : a = 1
    · exact Or.inl ha
    by_cases hb : b = 1
    · exact Or.inr hb
    have ha0 : a ≠ 0 := by intro h0; simp [h0] at hab; omega
    have hb0 : b ≠ 0 := by intro h0; simp [h0] at hab; omega
    exact False.elim (h ⟨a, b, by omega, by omega, hab⟩)

/-- A squarefree component congruent to one cannot contain a prime
congruent to two if at most one distinct such prime divides it. -/
theorem rigid_of_one {M : Nat} (hm : M % 3 = 1)
    (squarefree : ∀ p : Nat, IsPrime p → ¬ p * p ∣ M)
    (unique : ∀ {p q : Nat}, IsPrime p → p ∣ M → p % 3 = 2 →
      IsPrime q → q ∣ M → q % 3 = 2 → p = q)
    {p : Nat} (hp : IsPrime p) (hd : p ∣ M) : p % 3 = 1 := by
  obtain ⟨s, hs⟩ := hd
  have hprod := hm
  rw [hs, Nat.mul_mod] at hprod
  by_cases hzero : p % 3 = 0
  · simp [hzero] at hprod
  by_cases hone : p % 3 = 1
  · exact hone
  have htwo : p % 3 = 2 := by omega
  have hsTwo : s % 3 = 2 := by rw [htwo] at hprod; omega
  obtain ⟨q, hq, hqs, hqTwo⟩ := exists_prime_two s hsTwo
  have hsM : s ∣ M := hs ▸ Nat.dvd_mul_left s p
  have hpM : p ∣ M := hs ▸ Nat.dvd_mul_right p s
  have heq := unique hp hpM htwo hq (Nat.dvd_trans hqs hsM) hqTwo
  exact False.elim (squarefree p hp (hs ▸ Nat.mul_dvd_mul_left p (heq ▸ hqs)))

end ModThreeElementary
