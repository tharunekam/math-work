import Mathlib

namespace W13CubicHalfGap

-- Research draft; kernel verification pending.
-- A 2-adic obstruction, given the exact divisor multiplicativity at 4.
theorem mod_four_of_half_gap (l d r n : ℕ)
    (hpow : l ^ d % 4 = 3) (hw : 8 ∣ n)
    (hscore : n + 2 = r + 2 * l ^ d) : r % 8 = 4 := by
  omega

/-- An index congruent to 4 mod 8 has a factor 3 in its divisor count. -/
theorem three_dvd_tau_of_mod_eight (r : ℕ) (hr : r % 8 = 4) :
    3 ∣ r.divisors.card := by
  let a := r / 4
  have ha : Odd a := ⟨a / 2, by dsimp [a]; omega⟩
  have hr' : r = 4 * a := by dsimp [a]; omega
  have hcop : Nat.Coprime 4 a := by
    rw [show (4 : ℕ) = 2 ^ 2 by decide]
    exact ha.coprime_two_left.pow_left 2
  rw [hr', hcop.card_divisors_mul, show (4 : ℕ).divisors.card = 3 by decide]
  exact dvd_mul_right 3 _

theorem odd_half_gap_mod_four_obstruction (l d r n : ℕ)
    (hpow : l ^ d % 4 = 3) (hw : 8 ∣ n)
    (hscore : n + 2 = r + 2 * l ^ d)
    (htau : r.divisors.card = 2 * l ^ d)
    (h3 : ¬ 3 ∣ 2 * l ^ d) : False := by
  apply h3
  rw [← htau]
  exact three_dvd_tau_of_mod_eight r (mod_four_of_half_gap l d r n hpow hw hscore)

private def QR (x : ℕ) : Prop := x % 7 = 1 ∨ x % 7 = 2 ∨ x % 7 = 4

private theorem qr_mul {a b : ℕ} (ha : QR a) (hb : QR b) : QR (a * b) := by
  unfold QR at *
  rw [Nat.mul_mod]
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;> simp [ha, hb]

private theorem qr_pow {a : ℕ} (ha : QR a) (b : ℕ) : QR (a ^ b) := by
  induction b with
  | zero => decide
  | succ b ih => rw [pow_succ]; exact qr_mul ih ha

private theorem qr_of_cube (l : ℕ) (hl : l ^ 3 % 7 = 1) : QR l := by
  have hm : Nat.ModEq 7 l (l % 7) := by unfold Nat.ModEq; simp
  have hp := hm.pow 3
  change l ^ 3 % 7 = (l % 7) ^ 3 % 7 at hp
  have hlt := Nat.mod_lt l (by decide : 0 < 7)
  have hcases : l % 7 = 0 ∨ l % 7 = 1 ∨ l % 7 = 2 ∨ l % 7 = 3 ∨
      l % 7 = 4 ∨ l % 7 = 5 ∨ l % 7 = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> norm_num [QR, h, hl] at hp ⊢

private theorem square_zero_or_qr (s : ℕ) : s ^ 2 % 7 = 0 ∨ QR (s ^ 2) := by
  have hh : s ^ 2 % 7 = (s % 7) ^ 2 % 7 := by
    rw [pow_two, pow_two, Nat.mul_mod]
  have hlt := Nat.mod_lt s (by decide : 0 < 7)
  have hcases : s % 7 = 0 ∨ s % 7 = 1 ∨ s % 7 = 2 ∨ s % 7 = 3 ∨
      s % 7 = 4 ∨ s % 7 = 5 ∨ s % 7 = 6 := by omega
  rcases hcases with h | h | h | h | h | h | h <;> simp [QR, hh, h]

/-- No square residual cofactor is possible for the q=13, 7|r branch. -/
theorem nonsquare_cofactor_mod_seven (l a b s m : ℕ)
    (hl : l ^ 3 % 7 = 1) (hm : m % 7 = 3)
    (h : m = 11 ^ a * l ^ b * s ^ 2) : False := by
  have hqr : QR (11 ^ a * l ^ b) := qr_mul
    (qr_pow (show QR 11 by decide) a) (qr_pow (qr_of_cube l hl) b)
  rcases square_zero_or_qr s with hz | hs
  · rw [h, Nat.mul_mod, hz, mul_zero, Nat.zero_mod] at hm
    omega
  · have hprod := qr_mul hqr hs
    rw [← h] at hprod
    unfold QR at hprod
    omega

/-- The exponent budget, once the residual nonsquare cofactor has at least
 two divisors and cannot have exactly three. -/
theorem quotient_budget (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 2 ≤ c) (h3 : c ≠ 3) (hbudget : (a+1)*(b+1)*c ≤ 13) :
    c = 2 ∧ ((a = 1 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1)) := by
  have h4 : 4 ≤ (a+1)*(b+1) := by nlinarith
  have hc3 : c ≤ 3 := by
    by_contra hbad
    have hmul := Nat.mul_le_mul h4 (show 4 ≤ c by omega)
    omega
  have hce : c = 2 := by omega
  subst c
  have hab : (a+1)*(b+1) ≤ 6 := by omega
  have ha2 : a ≤ 2 := by
    by_contra hbad
    have hmul := Nat.mul_le_mul (show 4 ≤ a+1 by omega) (show 2 ≤ b+1 by omega)
    omega
  have hb2 : b ≤ 2 := by
    by_contra hbad
    have hmul := Nat.mul_le_mul (show 2 ≤ a+1 by omega) (show 4 ≤ b+1 by omega)
    omega
  have hnot : ¬ (a=2 ∧ b=2) := by rintro ⟨rfl,rfl⟩; omega
  omega

#print axioms mod_four_of_half_gap
#print axioms three_dvd_tau_of_mod_eight
#print axioms odd_half_gap_mod_four_obstruction
#print axioms nonsquare_cofactor_mod_seven
#print axioms quotient_budget
end W13CubicHalfGap
