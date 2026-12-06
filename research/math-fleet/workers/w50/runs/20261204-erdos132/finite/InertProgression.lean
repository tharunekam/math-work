import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic

namespace Erdos132.InertProgression

/-- The residue 4c−1 has Jacobi symbol +1 against c: c is congruent to the
square of the unit 2c modulo 4c−1. This includes composite moduli. -/
theorem residue_symbol (c : ℕ) (hc : 0 < c) : jacobiSym (c : ℤ) (4*c-1) = 1 := by
  let a := 2*c
  let t := 4*c-1
  have balance : t+1 = 2*a := by dsimp [a,t]; omega
  have coprime : Nat.gcd a t = 1 := by
    apply Nat.dvd_one.mp
    have next : Nat.gcd a t ∣ t+1 := by
      rw [balance]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_left a t) _
    simpa using Nat.dvd_sub next (Nat.gcd_dvd_right a t)
  have cast_t : (t : ℤ) = 4*(c : ℤ)-1 := by
    dsimp [t]
    rw [Nat.cast_sub (by omega : 1 ≤ 4*c)]
    push_cast
    ring
  have identity : (a : ℤ)^2 = (c : ℤ) + (c : ℤ)*(t : ℤ) := by
    rw [cast_t]
    dsimp [a]
    push_cast
    ring
  have same : (a : ℤ)^2 % (t : ℤ) = (c : ℤ) % (t : ℤ) := by
    rw [identity]
    simp
  have gcdZ : (a : ℤ).gcd (t : ℤ) = 1 := by simpa [Int.gcd] using coprime
  exact (jacobiSym.mod_left' same.symm).trans (jacobiSym.sq_one' gcdZ)

/-- Every prime in the *fixed* progression −1 modulo 4c is eligible for the
integral form x²+c y². The square root is a unit modulo p. -/
theorem eligible (c p : ℕ) (hc : 0 < c) (hp : p.Prime) (residue : p % (4*c) = 4*c-1) :
    p.Prime ∧ p%4 = 3 ∧ ∃ r : ℤ, (p : ℤ) ∣ r^2-(c : ℤ) ∧ ¬ (p : ℤ) ∣ r := by
  let _ : Fact p.Prime := ⟨hp⟩
  have size := Nat.mod_le p (4*c)
  have cp : c < p := by omega
  have balance : p+1 = (4*c)*(p/(4*c)+1) := by
    have h := Nat.mod_add_div p (4*c)
    rw [residue] at h
    rw [Nat.mul_add, Nat.mul_one]
    omega
  have four : p%4 = 3 := by
    have divisible : 4 ∣ p+1 := ⟨c*(p/(4*c)+1), by rw [balance]; ring⟩
    obtain ⟨j, hj⟩ := divisible
    omega
  have odd : Odd p := ⟨p/2, by omega⟩
  have sym : jacobiSym (c : ℤ) p = 1 := by
    rw [jacobiSym.mod_right' c odd, residue]
    exact residue_symbol c hc
  obtain ⟨u, hu⟩ := jacobiSym.isSquare_of_jacobiSym_eq_one sym
  let r : ℤ := u.val
  have cast_r : (r : ZMod p) = u := by
    change (((u.val : ℕ) : ℤ) : ZMod p) = u
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hu' : (c : ZMod p) = u*u := by simpa using hu
  have cnz : (c : ZMod p) ≠ 0 := by
    intro zero
    exact (not_le_of_gt cp) (Nat.le_of_dvd hc ((ZMod.natCast_eq_zero_iff c p).mp zero))
  refine ⟨hp, four, r, ?_, ?_⟩
  · apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    push_cast
    rw [cast_r, hu', pow_two, sub_self]
  · intro divides
    have zero := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr divides
    rw [cast_r] at zero
    exact cnz (by simpa [zero] using hu')

end Erdos132.InertProgression

#print axioms Erdos132.InertProgression.residue_symbol
#print axioms Erdos132.InertProgression.eligible
