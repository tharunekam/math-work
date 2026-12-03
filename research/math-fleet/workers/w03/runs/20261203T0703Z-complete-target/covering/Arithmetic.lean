import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Lattice.Fold

namespace OMA.CoverArithmetic

/-- A positive power of a prime cannot be absorbed into a core coprime to it. -/
theorem core_eq_of_prime_pow_mul_eq {p e f m n : ℕ}
    (hp : p.Prime) (hm : ¬ p ∣ m) (hn : ¬ p ∣ n)
    (h : p ^ e * m = p ^ f * n) : e = f ∧ m = n := by
  induction e generalizing f with
  | zero =>
    cases f with
    | zero => exact ⟨rfl, by simpa using h⟩
    | succ f =>
      apply False.elim (hm ?_)
      refine ⟨p ^ f * n, ?_⟩
      simpa [pow_succ', Nat.mul_assoc] using h
  | succ e ih =>
    cases f with
    | zero =>
      apply False.elim (hn ?_)
      refine ⟨p ^ e * m, ?_⟩
      simpa [pow_succ', Nat.mul_assoc] using h.symm
    | succ f =>
      have h' : p * (p ^ e * m) = p * (p ^ f * n) := by
        simpa only [pow_succ', Nat.mul_assoc] using h
      obtain ⟨hef, hmn⟩ := ih (Nat.mul_left_cancel hp.pos h')
      exact ⟨congrArg Nat.succ hef, hmn⟩

/-- Choose a fresh odd prime above the lifting prime and every previously used core. -/
theorem exists_fresh_odd_prime (p : ℕ) (S : Finset ℕ) :
    ∃ q : ℕ, q.Prime ∧ Odd q ∧ p < q ∧ ∀ m ∈ S, m < q := by
  obtain ⟨q, hq, hprime⟩ := Nat.exists_infinite_primes (max p (S.sup id) + 3)
  have hp := Nat.le_max_left p (S.sup id)
  have hs := Nat.le_max_right p (S.sup id)
  refine ⟨q, hprime, hprime.odd_of_ne_two (by omega), by omega, ?_⟩
  intro m hm
  have hle : m ≤ S.sup id := Finset.le_sup (f := id) hm
  omega

/-- Lifting an admissible odd modulus by an odd prime power preserves its conditions. -/
theorem lifted_modulus {p m : ℕ} (hp : Odd p) (hm : Odd m)
    (h1 : 1 < m) (e : ℕ) : Odd (p ^ e * m) ∧ 1 < p ^ e * m := by
  refine ⟨hp.pow.mul hm, h1.trans_le ?_⟩
  obtain ⟨k, hk⟩ := hp
  have hpos : 0 < p := by omega
  simpa using Nat.mul_le_mul_right m (Nat.pow_pos hpos (n := e))

theorem modulus_bound {p e m q : ℕ} (hp : 0 < p) (he : e ≤ q)
    (hm : m ≤ q) : p ^ e * m ≤ p ^ q * q :=
  Nat.mul_le_mul (Nat.pow_le_pow_right hp he) hm

end OMA.CoverArithmetic
