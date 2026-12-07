import Mathlib

namespace W9061570.FiniteR2

/-- Least significant bit comes first. -/
def exponent : List Bool → ℕ
  | [] => 0
  | b :: bs => 2 * exponent bs + (if b then 1 else 0)

def residue (m : ℕ) : List Bool → ℕ
  | [] => 1 % m
  | b :: bs =>
    let v := residue m bs
    (v * v * (if b then 10 else 1)) % m

theorem residue_correct (m : ℕ) (bs : List Bool) :
    residue m bs ≡ (10 : ℕ) ^ exponent bs [MOD m] := by
  induction bs with
  | nil => simp [residue, exponent, Nat.ModEq]
  | cons b bs ih =>
    have square := ih.mul ih
    cases b with
    | false =>
      change ((residue m bs * residue m bs * 1) % m) % m =
        10 ^ (2 * exponent bs + 0) % m
      simpa only [Nat.mod_mod, Nat.mul_one, Nat.add_zero, two_mul, pow_add] using square
    | true =>
      change ((residue m bs * residue m bs * 10) % m) % m =
        10 ^ (2 * exponent bs + 1) % m
      simpa only [Nat.mod_mod, pow_succ, two_mul, pow_add] using
        (square.mul (Nat.ModEq.refl 10))

structure Entry where
  index : ℕ
  divisor : ℕ
  bits : List Bool
  deriving DecidableEq

def check (r : Entry) : Bool :=
  decide (1 < r.divisor ∧ r.divisor ≤ 1000000000 ∧
    exponent r.bits = 12460 + 83338 * r.index ∧
    (35730 * residue (83339 * r.divisor) r.bits + 1) % (83339 * r.divisor) = 0)

def quotient (t : ℕ) : ℕ := (35730 * 10 ^ (12460 + 83338 * t) + 1) / 83339

theorem sound (r : Entry) (h : check r = true) :
    r.divisor ∣ quotient r.index ∧ ¬ (quotient r.index).Prime := by
  obtain ⟨hp, hp', he, hz⟩ := of_decide_eq_true h
  let m := 83339 * r.divisor
  have hc : 35730 * residue m r.bits + 1 ≡
      35730 * 10 ^ (12460 + 83338 * r.index) + 1 [MOD m] := by
    rw [← he]
    exact ((residue_correct m r.bits).mul_left 35730).add_right 1
  have hd : m ∣ 35730 * 10 ^ (12460 + 83338 * r.index) + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    change _ % m = _ % m at hc
    exact hc.symm.trans hz
  obtain ⟨k, hk⟩ := hd
  have hq : quotient r.index = r.divisor * k := by
    unfold quotient
    rw [hk]
    dsimp only [m]
    rw [Nat.mul_assoc, Nat.mul_div_cancel_left _ (by decide)]
  have hdq : r.divisor ∣ quotient r.index := ⟨k, hq⟩
  refine ⟨hdq, ?_⟩
  intro hprime
  have hsame := (Nat.dvd_prime hprime).mp hdq
  have heq : r.divisor = quotient r.index := hsame.resolve_left (by omega)
  have hlarge : (10 : ℕ) ^ 12 ≤ 10 ^ (12460 + 83338 * r.index) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  have hsmall : 83339 * quotient r.index = 35730 * 10 ^ (12460 + 83338 * r.index) + 1 := by
    rw [hq, hk]
    dsimp only [m]
    exact (Nat.mul_assoc _ _ _).symm
  rw [← heq] at hsmall
  norm_num at hlarge
  omega

end W9061570.FiniteR2
