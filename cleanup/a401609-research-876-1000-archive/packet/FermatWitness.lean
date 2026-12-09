import Std

namespace FermatWitness

/-- Binary modular exponentiation, structural in a supplied bit bound. -/
def residue (base modulus : Nat) : Nat → Nat → Nat
  | 0, _ => 1 % modulus
  | bits + 1, exponent =>
    let half := residue base modulus bits (exponent / 2)
    let square := half * half % modulus
    if exponent % 2 = 0 then square else square * base % modulus

theorem residue_eq (base modulus bits exponent : Nat) (h : exponent < 2 ^ bits) :
    residue base modulus bits exponent = base ^ exponent % modulus := by
  induction bits generalizing exponent with
  | zero =>
    have : exponent = 0 := by simpa using Nat.le_of_lt_succ h
    simp [this, residue]
  | succ bits ih =>
    have hh : exponent / 2 < 2 ^ bits := Nat.div_lt_of_lt_mul (by
      simpa [Nat.pow_succ, Nat.mul_comm] using h)
    have hs : (base ^ (exponent / 2) % modulus * (base ^ (exponent / 2) % modulus)) % modulus =
        base ^ ((exponent / 2) * 2) % modulus := by
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_mul, Nat.pow_two]
    simp only [residue, ih _ hh, hs]
    split
    next he =>
      have hEven : exponent / 2 * 2 = exponent := by omega
      rw [hEven]
    next he =>
      have hOdd : (exponent / 2 * 2).succ = exponent := by omega
      rw [Nat.mod_mul_mod, ← Nat.pow_succ, hOdd]

/-- This predicate rules out the universal Frobenius congruence for a prime modulus. -/
def rejects (base modulus bits : Nat) : Bool :=
  (modulus < 2 ^ bits) && (residue base modulus bits modulus != base % modulus)

theorem rejects_sound {base modulus bits : Nat} (h : rejects base modulus bits = true) :
    base ^ modulus % modulus ≠ base % modulus := by
  simp [rejects] at h
  simpa [residue_eq base modulus bits modulus h.1] using h.2

example : rejects 2 91 7 = true := by decide +kernel
example : rejects 2 97 7 = false := by decide +kernel
#print axioms rejects_sound
end FermatWitness
