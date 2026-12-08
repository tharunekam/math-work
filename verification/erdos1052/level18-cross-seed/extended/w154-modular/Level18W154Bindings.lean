prelude
import Unitary53OddPaths
import Level18W154Transfer

/-! Instantiate the table-independent path laws with W154's original unitary-perfect-number theorems. -/
namespace Level18W154Bindings

theorem equations : Level18W154Transfer.PathEquations Unitary53OddPaths.follows where
  nil _ _ _ := rfl
  cons _ _ _ _ _ := rfl

theorem laws {n : Nat} (h : Erdos1052.IsUnitaryPerfect n)
    (hUnique : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 53) :
    Level18W154Transfer.Implications Unitary53OddPaths.follows
      (fun p : Nat => p.Prime ∧ p ≠ 2 ∧ p ≠ 53) (n.factorization 53) where
  square := fun {good} ordinary {m q p r} xs qm rm route hit modular =>
    Unitary53OddPaths.square_path (good := good) (m := m) (q := q) (p := p) (r := r)
      h hUnique ordinary xs qm rm route hit modular
  meeting := fun {good} ordinary {m q p s r} xs ys qm rm left right distinct lhs rhs modular =>
    Unitary53OddPaths.meeting_paths (good := good) (m := m) (q := q) (p := p) (s := s) (r := r)
      h hUnique ordinary xs ys qm rm left right distinct lhs rhs modular

end Level18W154Bindings
