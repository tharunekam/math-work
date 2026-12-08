module
prelude
public import Mathlib.Data.Nat.Prime.Defs
public import ModThreeElementary

/-! The elementary modulo-three argument in Mathlib's primality notation. -/
public section

namespace ModThreeRigidity

/-- Mathlib's irreducibility criterion agrees with the elementary
factor-pair criterion for natural numbers. -/
theorem prime_iff {p : ℕ} : p.Prime ↔ ModThreeElementary.IsPrime p := by
  constructor
  · intro h
    refine ⟨h.two_le, ?_⟩
    intro a b hab
    simpa only [Nat.isUnit_iff] using h.isUnit_or_isUnit hab
  · intro h
    refine ⟨?_, ?_⟩
    · intro hu
      have hone := Nat.isUnit_iff.mp hu
      have htwo := h.1
      omega
    · intro a b hab
      simpa only [Nat.isUnit_iff] using h.2 a b hab

theorem exists_prime_two {M : ℕ} (hm : M % 3 = 2) :
    ∃ p, p.Prime ∧ p ∣ M ∧ p % 3 = 2 := by
  obtain ⟨p, hp, hd, hr⟩ := ModThreeElementary.exists_prime_two M hm
  exact ⟨p, prime_iff.mpr hp, hd, hr⟩

theorem rigid_of_one {M : ℕ} (hm : M % 3 = 1)
    (squarefree : ∀ p : ℕ, p.Prime → ¬ p * p ∣ M)
    (unique : ∀ {p q : ℕ}, p.Prime → p ∣ M → p % 3 = 2 →
      q.Prime → q ∣ M → q % 3 = 2 → p = q)
    {p : ℕ} (hp : p.Prime) (hd : p ∣ M) : p % 3 = 1 :=
  ModThreeElementary.rigid_of_one hm
    (fun q hq => squarefree q (prime_iff.mpr hq))
    (fun hq dq rq hr dr rr => unique (prime_iff.mpr hq) dq rq (prime_iff.mpr hr) dr rr)
    (prime_iff.mp hp) hd

end ModThreeRigidity
