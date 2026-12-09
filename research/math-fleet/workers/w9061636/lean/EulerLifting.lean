import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace BealCM

/-- The exponent can be prime and exceed any prescribed bound for each fixed local modulus. -/
theorem prime_exponent_lift (m z B : ℕ) (hm : 0 < m) (hc : z.Coprime m) :
    ∃ p : ℕ, p.Prime ∧ B < p ∧ z ^ p ≡ z [MOD m] := by
  obtain ⟨p, hp, hB, hclass⟩ := Nat.exists_prime_gt_modEq_one B (Nat.totient_pos.mpr hm).ne'
  obtain ⟨k, hk⟩ := hclass.symm.dvd'
  have hexp : p = m.totient * k + 1 := by have := hp.two_le; omega
  refine ⟨p, hp, hB, ?_⟩
  rw [hexp, pow_succ, pow_mul]
  simpa using ((Nat.ModEq.pow_totient hc).pow k).mul_right z

#print axioms prime_exponent_lift
end BealCM
