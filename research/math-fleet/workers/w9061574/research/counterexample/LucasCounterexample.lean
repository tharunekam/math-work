import Mathlib

namespace Erdos203Work.LucasCertificate

/-- The low binary digits of a natural number (least significant first). -/
private def lowBits : ℕ → ℕ → ℕ
  | 0, _ => 0
  | s + 1, n =>
    let q := lowBits s (n / 2)
    if n % 2 = 0 then q + q else q + q + 1

/-- Modular exponentiation along precisely the same binary digits. -/
private def binPow {G : Type*} [Monoid G] (g : G) : ℕ → ℕ → G
  | 0, _ => 1
  | s + 1, n =>
    let z := binPow g s (n / 2)
    if n % 2 = 0 then z * z else z * z * g

private theorem binPow_spec {G : Type*} [Monoid G] (g : G) (s n : ℕ) :
    g ^ lowBits s n = binPow g s n := by
  induction s generalizing n with
  | zero => simp [lowBits, binPow]
  | succ s ih =>
    simp only [lowBits, binPow]
    split <;> simp [pow_add, ih]

private theorem bits_value {G : Type*} [Monoid G] {g b : G} {n : ℕ}
    (hn : lowBits 45 n = n) (hb : binPow g 45 n = b) : g ^ n = b := by
  simpa only [hn,hb] using binPow_spec g 45 n

private theorem bits_ne_one {G : Type*} [Monoid G] {g : G} {n : ℕ}
    (hn : lowBits 45 n = n) (h : binPow g 45 n ≠ 1) : g ^ n ≠ 1 := by
  simpa only [← binPow_spec, hn] using h

set_option maxRecDepth 4096 in
/-- The term with exponents (4,2) excludes the first diagonal multiplier
as a solution of the full Erdős problem. -/
theorem small_candidate_counterexample : Nat.Prime 23897185986673 := by
  let g : ZMod 23897185986673 := 5
  apply lucas_primality 23897185986673 g
  · exact bits_value (by decide) (by decide)
  · intro q hq hd
    have hf : (23897185986673 - 1 : ℕ) = 2 * (2 * (2 * (2 * (3 * (3 * (31 * (19139 * 279707))))))) := by decide
    rw [hf] at hd
    simp only [hq.dvd_mul, Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 2), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 3), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 31), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 19139), Nat.prime_dvd_prime_iff_eq hq (by norm_num1 : Nat.Prime 279707)] at hd
    rcases hd with h | h | h | h | h | h | h | h | h <;> subst q <;>
      exact bits_ne_one (by decide) (by decide)

theorem first_multiplier_fails :
    ¬ (∀ k l : ℕ, ¬ (2 ^ k * 3 ^ l * 165952680463 + 1).Prime) := by
  intro h
  exact h 4 2 small_candidate_counterexample

end Erdos203Work.LucasCertificate
