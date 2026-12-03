import Mathlib

/-!
Structural consequences of exact small-prime alignment for a descending window.

The interface uses explicit equations and divisibility hypotheses: for every
1 ≤ c ≤ L, N + 1 = c * (r c + 1), and p * c divides N + 1 for every prime
p ≤ L. These are the common arithmetic consequences of the deep Mersenne R4
alignment. The theorem does not assume any central-binomial divisibility.
-/

namespace Research.Erdos396.AlignedWindow

/-- The normalized factors are rough and pairwise coprime, and every original
window term is nonsquare. The modulus-three conclusion is retained explicitly. -/
theorem obstruction (N L : ℕ) (r : ℕ → ℕ) (hL : 3 ≤ L)
    (hfactor : ∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1))
    (halign : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) :
    (∀ c : ℕ, 1 ≤ c → c ≤ L →
      (∀ p : ℕ, p.Prime → p ≤ L → ¬ p ∣ r c) ∧
      r c % 3 = 2 ∧ c.Coprime (r c) ∧ ¬ IsSquare (N + 1 - c)) ∧
    (Set.Icc 1 L).Pairwise (fun c d => (r c).Coprime (r d)) := by
  have hplus (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : p ∣ r c + 1 := by
    have hmul : c * p ∣ c * (r c + 1) := by
      rw [Nat.mul_comm c p, ← hfactor c hc1 hcL]
      exact halign c hc1 hcL p hp hpL
    exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < c) hmul
  have hsmall (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L)
      (p : ℕ) (hp : p.Prime) (hpL : p ≤ L) : ¬ p ∣ r c := by
    intro hpr
    have hone : p ∣ 1 :=
      (Nat.dvd_add_iff_right hpr).mpr (hplus c hc1 hcL p hp hpL)
    have hle : p ≤ 1 := Nat.le_of_dvd (by decide) hone
    have hge := hp.two_le
    omega
  have hmod (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) : r c % 3 = 2 := by
    have hz := Nat.mod_eq_zero_of_dvd (hplus c hc1 hcL 3 (by norm_num) hL)
    omega
  have hcoprime (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) : c.Coprime (r c) := by
    by_contra hnot
    obtain ⟨p, hp, hpc, hpr⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
    exact hsmall c hc1 hcL p hp
      ((Nat.le_of_dvd (by omega : 0 < c) hpc).trans hcL) hpr
  have hnonsquare (c : ℕ) (hc1 : 1 ≤ c) (hcL : c ≤ L) :
      ¬ IsSquare (N + 1 - c) := by
    intro hsq
    have hterm : N + 1 - c = c * r c := by
      rw [hfactor c hc1 hcL, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
    have hprod : IsSquare (c * r c) := by simpa only [hterm] using hsq
    have hrsq : IsSquare (r c) := by
      apply Nat.isSquare_iff_even_factorization.mpr
      intro p hp
      by_cases hpr : p ∣ r c
      · have hpc : ¬ p ∣ c := by
          intro hpc
          exact hsmall c hc1 hcL p hp
            ((Nat.le_of_dvd (by omega : 0 < c) hpc).trans hcL) hpr
        have heven := Nat.isSquare_iff_even_factorization.mp hprod p hp
        rw [Nat.factorization_mul_apply_of_coprime (hcoprime c hc1 hcL),
          Nat.factorization_eq_zero_of_not_dvd hpc, Nat.zero_add] at heven
        exact heven
      · rw [Nat.factorization_eq_zero_of_not_dvd hpr]
        exact ⟨0, rfl⟩
    obtain ⟨a, ha⟩ := hrsq
    have hrem := hmod c hc1 hcL
    rw [ha, Nat.mul_mod] at hrem
    have hab : a % 3 < 3 := Nat.mod_lt a (by decide)
    have hcases : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases hcases with h | h | h <;> norm_num [h] at hrem
  refine ⟨fun c hc1 hcL =>
    ⟨hsmall c hc1 hcL, hmod c hc1 hcL, hcoprime c hc1 hcL,
      hnonsquare c hc1 hcL⟩, ?_⟩
  intro c hc d hd hcd
  by_contra hnot
  obtain ⟨p, hp, hpc, hpd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnot
  have hLp : L < p := by
    by_contra hle
    exact hsmall c hc.1 hc.2 p hp (by omega) hpc
  have hcmod : (N + 1) % p = c := by
    calc
      (N + 1) % p = (c * r c + c) % p := by
        rw [hfactor c hc.1 hc.2, Nat.mul_add, Nat.mul_one]
      _ = c := by
        simp only [Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpc c),
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hc.2.trans_lt hLp)]
  have hdmod : (N + 1) % p = d := by
    calc
      (N + 1) % p = (d * r d + d) % p := by
        rw [hfactor d hd.1 hd.2, Nat.mul_add, Nat.mul_one]
      _ = d := by
        simp only [Nat.add_mod,
          Nat.mod_eq_zero_of_dvd (Nat.dvd_mul_left_of_dvd hpd d),
          Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (hd.2.trans_lt hLp)]
  exact hcd (hcmod.symm.trans hdmod)

/-- Moving the endpoint cannot put a term `4 * x^4` anywhere inside an aligned
window. This excludes every translation retaining that square central term. -/
theorem not_translated_fourth_power (N L : ℕ) (r : ℕ → ℕ) (hL : 3 ≤ L)
    (hfactor : ∀ c : ℕ, 1 ≤ c → c ≤ L → N + 1 = c * (r c + 1))
    (halign : ∀ c : ℕ, 1 ≤ c → c ≤ L →
      ∀ p : ℕ, p.Prime → p ≤ L → p * c ∣ N + 1) :
    ∀ j : ℕ, j < L → ∀ x : ℕ, N ≠ 4 * x ^ 4 + j := by
  intro j hj x heq
  have hns := ((obstruction N L r hL hfactor halign).1
    (j + 1) (by omega) (by omega)).2.2.2
  apply hns
  refine ⟨2 * x ^ 2, ?_⟩
  have hterm : N + 1 - (j + 1) = 4 * x ^ 4 := by omega
  rw [hterm]
  ring

end Research.Erdos396.AlignedWindow
