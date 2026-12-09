module
prelude
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.NumberTheory.LSeries.PrimesInAP

@[expose] public section

namespace CofactorDirichlet
/-- Dirichlet's theorem in the precise natural-number form used by the cofactor progression. -/
theorem prime_gt (n : ℕ) {q a : ℕ} (hq : q ≠ 0) (h : a.Coprime q) :
    ∃ p > n, p.Prime ∧ p ≡ a [MOD q] := Nat.forall_exists_prime_gt_and_modEq n hq h
end CofactorDirichlet
