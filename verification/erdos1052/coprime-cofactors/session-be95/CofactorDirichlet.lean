module
prelude
public import DirichletOriginal

@[expose] public section
namespace CofactorDirichlet

/-- Dirichlet's theorem for the arithmetic progression used in the cofactor CRT construction. -/
theorem prime_gt (n : Nat) {q a : Nat} (hq : q ≠ 0) (h : Nat.Coprime a q) :
    ∃ p : Nat, n < p ∧ Nat.Prime p ∧ Nat.ModEq q p a :=
  Nat.forall_exists_prime_gt_and_modEq n hq h

end CofactorDirichlet
