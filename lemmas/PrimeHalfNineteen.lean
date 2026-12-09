import PrimeHalfDescent

/-! The residue-class bounds for an ordinary prime-half chain in the absence of 19. -/

namespace PrimeHalfNineteen

open Level24PrimeHalves (halfIter)
open ModThreeElementary (IsPrime)

/-- A component whose product is not one modulo eleven has a prime divisor
with the same nonidentity property. No squarefreeness hypothesis is used. -/
theorem prime_divisor_nonone (m M : Nat) (hm : 1 < m) : 1 < M → M % m ≠ 1 →
    ∃ p : Nat, IsPrime p ∧ p ∣ M ∧ p % m ≠ 1 := by
  refine Nat.strongRecOn M ?_
  intro N ih hN hr
  by_cases split : ∃ a b : Nat, 2 ≤ a ∧ 2 ≤ b ∧ N = a * b
  · obtain ⟨a, b, ha, hb, hab⟩ := split
    have la := Nat.mul_le_mul_left a hb
    have lb := Nat.mul_le_mul_right b ha
    have alt : a < N := by omega
    have blt : b < N := by omega
    by_cases ra : a % m = 1
    · have rb : b % m ≠ 1 := by
        intro h
        apply hr
        rw [hab, Nat.mul_mod, ra, h, Nat.one_mul, Nat.mod_eq_of_lt hm]
      obtain ⟨p, hpr, hd, hres⟩ := ih b blt hb rb
      exact ⟨p, hpr, Nat.dvd_trans hd (hab ▸ Nat.dvd_mul_left b a), hres⟩
    · obtain ⟨p, hpr, hd, hres⟩ := ih a alt ha ra
      exact ⟨p, hpr, Nat.dvd_trans hd (hab ▸ Nat.dvd_mul_right a b), hres⟩
  · refine ⟨N, ⟨hN, ?_⟩, Nat.dvd_refl N, hr⟩
    intro a b hab
    by_cases ha : a = 1
    · exact Or.inl ha
    by_cases hb : b = 1
    · exact Or.inr hb
    have a0 : a ≠ 0 := by intro h; simp [h] at hab; omega
    have b0 : b ≠ 0 := by intro h; simp [h] at hab; omega
    exact False.elim (split ⟨a, b, by omega, by omega, hab⟩)

/-- One less than the first power j with r = 1 − 2^j modulo 19, truncated at zero. -/
def bound : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 8
  | 3 => 9
  | 4 => 3
  | 5 => 10
  | 6 => 6
  | 7 => 4
  | 8 => 14
  | 9 => 11
  | 10 => 16
  | 11 => 7
  | 12 => 2
  | 13 => 5
  | 14 => 13
  | 15 => 15
  | 16 => 1
  | 17 => 12
  | 18 => 0
  | _ => 0

private theorem bounds_table : ∀ r : Fin 19, r.val ≠ 1 → ∃ j : Fin 18,
    j.val ≤ bound r.val + 1 ∧ ∀ z : Fin 19,
      (2^j.val * z.val + 1) % 19 = (r.val + 2^j.val) % 19 → z.val = 0 := by
  decide

/-- Exact upper bound supplied by the residue hit for the seed class. -/
theorem first_composite {n p : Nat} (start : p ∣ n) (prime : IsPrime p)
    (gt : 5 < p) (ordinary : p ≠ 53) (active : p % 19 ≠ 1) (absent : ¬ 19 ∣ n)
    (close : ∀ q : Nat, IsPrime q → 5 < q → q ≠ 53 → q ∣ n → (q+1)/2 ∣ n) :
    ∃ k : Nat, 1 ≤ k ∧ k ≤ bound (p % 19) ∧ (∀ i : Nat, i < k → IsPrime (halfIter i p)) ∧
      halfIter k p ∣ n ∧ 1 < halfIter k p ∧ ¬ IsPrime (halfIter k p) := by
  apply PrimeHalfDescent.first_composite_of_strike start prime gt ordinary (by decide : 0 < 19) absent close
  let r : Fin 19 := ⟨p % 19, Nat.mod_lt _ (by decide)⟩
  obtain ⟨j, hbound, strike⟩ := bounds_table r active
  exact ⟨j.val, hbound, strike⟩

theorem bound_le {p : Nat} : bound (p % 19) ≤ 16 := by
  have tab : ∀ r : Fin 19, bound r.val ≤ 16 := by decide
  exact tab ⟨_, Nat.mod_lt p (by decide)⟩

end PrimeHalfNineteen
