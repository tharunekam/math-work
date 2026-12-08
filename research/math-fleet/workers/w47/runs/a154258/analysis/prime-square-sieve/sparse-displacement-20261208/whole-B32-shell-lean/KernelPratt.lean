import Mathlib.NumberTheory.LucasPrimality

namespace A154258.KernelPratt

/-- Little-endian binary digits of a natural exponent. -/
def value : List Bool → ℕ
  | [] => 0
  | false :: bs => value bs * 2
  | true :: bs => value bs * 2 + 1

/-- Reduce after every multiplication. All numerical certificate checks use kernel reduction. -/
def modPow (n a : ℕ) : List Bool → ℕ
  | [] => 1
  | false :: bs => let r := modPow n a bs; (r * r) % n
  | true :: bs => let r := modPow n a bs; (r * r * a) % n

theorem modPow_cast (n a : ℕ) (bs : List Bool) :
    (modPow n a bs : ZMod n) = (a : ZMod n) ^ value bs := by
  induction bs with
  | nil => simp [modPow, value]
  | cons b bs ih =>
    cases b
    · simp only [modPow, value, ZMod.natCast_mod, Nat.cast_mul, ih, pow_mul, pow_two]
    · simp only [modPow, value, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ, pow_mul, pow_zero, one_mul]

theorem power_one {n a e : ℕ} (bs : List Bool) (size : value bs = e)
    (check : modPow n a bs = 1) : (a : ZMod n) ^ e = 1 := by
  rw [← size, ← modPow_cast, check, Nat.cast_one]

theorem power_ne_one {n a e : ℕ} (bs : List Bool) (size : value bs = e)
    (check : (modPow n a bs : ZMod n) ≠ 1) : (a : ZMod n) ^ e ≠ 1 := by
  rw [← size, ← modPow_cast]
  exact check

def Checks (n a : ℕ) : List ℕ → Prop
  | [] => True
  | q :: ps => q.Prime ∧ (a : ZMod n) ^ ((n-1)/q) ≠ 1 ∧ Checks n a ps

private theorem factor_test {n a q : ℕ} (prime : q.Prime) (ps : List ℕ)
    (checked : Checks n a ps) (divides : q ∣ ps.prod) :
    (a : ZMod n) ^ ((n-1)/q) ≠ 1 := by
  induction ps with
  | nil =>
    have d : q ∣ 1 := by simpa only [List.prod_nil] using divides
    have bound := Nat.le_of_dvd (by decide : 0 < 1) d
    have lower := prime.two_le
    omega
  | cons p ps ih =>
    obtain ⟨pp, hp, rest⟩ := checked
    rw [List.prod_cons] at divides
    rcases prime.dvd_mul.mp divides with h | h
    · rcases pp.eq_one_or_self_of_dvd q h with eq | eq
      · exact False.elim (prime.ne_one eq)
      · simpa only [eq] using hp
    · exact ih rest h

theorem prime_of_checked (n a : ℕ) (ps : List ℕ) (product : ps.prod = n - 1)
    (full : (a : ZMod n) ^ (n-1) = 1) (checks : Checks n a ps) : n.Prime := by
  apply lucas_primality n (a : ZMod n) full
  intro q prime divides
  apply factor_test prime ps checks
  simpa only [product] using divides

#print axioms prime_of_checked

end A154258.KernelPratt
