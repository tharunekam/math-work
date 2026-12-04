import Mathlib.NumberTheory.LucasPrimality
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.ReduceModChar

namespace LucasCertificate

/-- Each pair contains a prime base and its exponent in the supplied factorization. -/
private def factorProduct : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (q, k) :: rest => q ^ k * factorProduct rest

private def factorChecks (p : ℕ) (a : ZMod p) : List (ℕ × ℕ) → Prop
  | [] => True
  | (q, _) :: rest => q.Prime ∧ a ^ ((p - 1) / q) ≠ 1 ∧ factorChecks p a rest

private theorem coversDivisors {p q : ℕ} {a : ZMod p} (hq : q.Prime)
    (fs : List (ℕ × ℕ)) (checks : factorChecks p a fs) (hd : q ∣ factorProduct fs) :
    a ^ ((p - 1) / q) ≠ 1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons pair rest ih =>
    obtain ⟨r, k⟩ := pair
    obtain ⟨hr, hpower, hrest⟩ := checks
    obtain hfirst | hlater := hq.dvd_mul.mp hd
    · have e := (Nat.prime_dvd_prime_iff_eq hq hr).mp (hq.dvd_of_dvd_pow hfirst)
      rw [e]
      exact hpower
    · exact ih hrest hlater

private theorem ofFactors (p : ℕ) (a : ZMod p) (fs : List (ℕ × ℕ))
    (hfac : p - 1 = factorProduct fs) (ha : a ^ (p - 1) = 1)
    (checks : factorChecks p a fs) : p.Prime :=
  lucas_primality p a ha fun _ hq hd => coversDivisors hq fs checks (hfac ▸ hd)

end LucasCertificate
